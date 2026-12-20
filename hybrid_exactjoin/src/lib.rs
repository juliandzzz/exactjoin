//! Exact materialized binary / flat / nested Cycle optimizer.
//! See [`Query::new`] for cardinality and schema conventions.
mod budgets;
mod cover;
mod search;

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

pub use search::{Answer, Stats, solve};

/// Integer masks bound exponential support tables; schema masks are independent.
pub const MAX_SITES: usize = 18;
type Mask = usize;
type Schema = u128;

pub(crate) fn bits(mut mask: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

fn leaves(mask: Mask) -> impl Iterator<Item = Mask> {
    bits(mask).map(|i| 1 << i)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Policy {
    Keep,
    Project,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Binary,
    Flat,
    Nested,
}

/// A leaf is a zero-based site; a join with three or more children is an atom.
#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum Plan {
    Leaf(usize),
    Join(Vec<Plan>),
}

/// Connected support table shared between solves. Costs are integral ticks at `scale`.
pub struct Query {
    full: Mask,
    edges: Vec<Mask>,
    keep: Vec<Schema>,
    project: Vec<Schema>,
    rank: Vec<usize>,
    supports: Vec<Mask>,
    pay: Vec<BigInt>,
    price: Vec<BigRational>,
    scale: BigInt,
}

impl Query {
    /// Each attribute is a nonempty site mask with selectivity in (0,1].
    /// Duplicate scopes are distinct ECs. Each additional occurrence multiplies
    /// the support cardinality by its selectivity, unless a complete nonnegative
    /// table keyed by connected masks (including all leaves) is supplied.
    /// Rejects disconnected queries, more than 128 ECs or more than `MAX_SITES` sites.
    pub fn new(
        bases: Vec<BigInt>,
        attrs: Vec<(Mask, BigRational)>,
        mut table: Option<HashMap<Mask, BigRational>>,
    ) -> Result<Self, &'static str> {
        let n = bases.len();
        if !(1..=MAX_SITES).contains(&n) || bases.iter().any(|b| b <= &BigInt::zero()) {
            return Err("expected 1..=18 positive base sizes");
        }
        let full = (1 << n) - 1;
        if attrs.len() > Schema::BITS as usize {
            return Err("expected at most 128 ECs");
        }
        let mut incident = vec![0u128; n];
        let mut adj = vec![0; n];
        for (j, (scope, f)) in attrs.iter().enumerate() {
            if *scope == 0 || *scope > full || f <= &BigRational::zero() || f > &BigRational::one()
            {
                return Err("invalid EC mask or selectivity");
            }
            for i in bits(*scope) {
                incident[i] |= 1 << j;
                adj[i] |= scope;
            }
        }
        let mut keep = vec![0; full + 1];
        let mut connected = vec![false; full + 1];
        let mut rank = vec![0; full + 1];
        let mut supports = Vec::new();
        let mut price = vec![BigRational::zero(); full + 1];
        let mut scale = BigInt::one();
        for s in 1..=full {
            keep[s] = keep[s & (s - 1)] | incident[s.trailing_zeros() as usize];
            // A connected support has a removable non-cut site. Compute only
            // from a connected deletion, so the intermediate rank is unsigned.
            let Some(i) = bits(s).find(|&i| {
                let r = s ^ (1 << i);
                r == 0 || connected[r] && adj[i] & r != 0
            }) else {
                continue;
            };
            let r = s ^ (1 << i);
            let mut shared = keep[r] & incident[i];
            rank[s] = rank[r] + shared.count_ones() as usize - usize::from(r != 0);
            let c = if let Some(values) = &mut table {
                let value = values.remove(&s).ok_or("missing connected support")?;
                if value < BigRational::zero()
                    || (r == 0 && (!value.is_integer() || value.numer() != &bases[i]))
                {
                    return Err("negative price or mismatched base");
                }
                value
            } else if r == 0 {
                BigRational::from_integer(bases[i].clone())
            } else {
                let mut value = &price[r] * &bases[i];
                while shared != 0 {
                    value *= &attrs[shared.trailing_zeros() as usize].1;
                    shared &= shared - 1;
                }
                value
            };
            scale = scale.lcm(c.denom());
            price[s] = c;
            connected[s] = true;
            supports.push(s);
        }
        if !connected[full] {
            return Err("disconnected query");
        }
        if table.is_some_and(|t| !t.is_empty()) {
            return Err("extraneous support");
        }
        let mut pay = vec![BigInt::zero(); full + 1];
        for &s in &supports {
            pay[s] = price[s].numer() * (&scale / price[s].denom());
            if price[s] < BigRational::one() {
                price[s] = BigRational::one();
            }
        }
        supports.sort_unstable_by_key(|s| (s.count_ones(), *s));
        let project = (0..=full)
            .map(|s| {
                if s.is_power_of_two() {
                    keep[s]
                } else {
                    keep[s] & keep[full ^ s]
                }
            })
            .collect();
        Ok(Self {
            full,
            edges: attrs.into_iter().map(|(e, _)| e).collect(),
            keep,
            project,
            rank,
            supports,
            pay,
            price,
            scale,
        })
    }

    fn nonleaves(&self) -> impl Iterator<Item = Mask> + '_ {
        self.supports
            .iter()
            .copied()
            .skip(self.full.count_ones() as usize)
    }

    fn rank(&self, s: Mask) -> usize {
        self.rank[s]
    }

    fn output_ticks(&self, s: Mask) -> &BigInt {
        &self.pay[s]
    }

    /// The work of every eligible atom, even at zero cardinality, is >= 1.
    fn atom_floor(&self, paid: &BigInt) -> BigInt {
        paid + &self.scale
    }

    fn admits_leaf_atom(&self, budget: &BigInt) -> bool {
        budget > &self.scale
    }

    fn threshold(&self, cap: &BigRational) -> BigInt {
        (cap.numer() * &self.scale).div_ceil(cap.denom())
    }

    fn schema(&self, p: Policy) -> &[Schema] {
        match p {
            Policy::Keep => &self.keep,
            Policy::Project => &self.project,
        }
    }

    fn units(&self, ticks: BigInt) -> BigRational {
        BigRational::new(ticks, self.scale.clone())
    }

    fn rows(&self, blocks: &[Mask], schema: &[Schema]) -> Vec<Mask> {
        let mut rows = vec![0; self.edges.len()];
        for (i, &b) in blocks.iter().enumerate() {
            let mut v = schema[b];
            while v != 0 {
                rows[v.trailing_zeros() as usize] |= 1 << i;
                v &= v - 1;
            }
        }
        rows.retain(|&r| r != 0);
        rows
    }

    fn work(&self, blocks: &[Mask], rows: &[Mask]) -> BigInt {
        let prices: Vec<_> = blocks.iter().map(|&b| self.price[b].clone()).collect();
        cover::tariff(&prices, rows) * &self.scale
    }

    fn leaf_work(&self, s: Mask) -> BigInt {
        let blocks: Vec<_> = leaves(s).collect();
        self.work(&blocks, &self.rows(&blocks, &self.keep))
    }

    /// Cost of a single all-leaf atom if legal; independent of retention policy.
    pub fn full_atom(&self) -> Option<BigRational> {
        let s = self.full;
        (s.count_ones() >= 3 && self.rank[s] > 0)
            .then(|| self.units(&self.pay[s] + self.leaf_work(s)))
    }

    /// Recompute legality and cost from the tree, checking quotient rank directly.
    pub fn replay(&self, plan: &Plan, policy: Policy, mode: Mode) -> Option<BigRational> {
        let (s, c) = self.evaluate(plan, policy, mode)?;
        (s == self.full).then(|| self.units(c))
    }

    fn evaluate(&self, plan: &Plan, policy: Policy, mode: Mode) -> Option<(Mask, BigInt)> {
        let children = match plan {
            Plan::Leaf(i) => {
                return (*i < self.full.count_ones() as usize).then(|| (1 << i, BigInt::zero()));
            }
            Plan::Join(children) if children.len() >= 2 => children,
            _ => return None,
        };
        let mut s = 0;
        let mut total = BigInt::zero();
        let mut blocks = Vec::new();
        for child in children {
            let (b, c) = self.evaluate(child, policy, mode)?;
            if s & b != 0 {
                return None;
            }
            blocks.push(b);
            s |= b;
            total += c;
        }
        if self.price[s].is_zero() {
            return None;
        } // disconnected (connected prices clamp to one)
        if blocks.len() >= 3 {
            if mode == Mode::Binary
                || mode == Mode::Flat && blocks.iter().any(|b| !b.is_power_of_two())
            {
                return None;
            }
            let rows = self.rows(&blocks, self.schema(policy));
            if rows
                .iter()
                .map(|r| r.count_ones() as usize - 1)
                .sum::<usize>()
                < blocks.len()
            {
                return None;
            }
            total += self.work(&blocks, &rows);
        }
        Some((s, total + &self.pay[s]))
    }
}
/// Exact joint AGM ceiling. Row masks index input columns; repeated rows are allowed.
/// Invalid dimensions, empty traces or prices below one are rejected.
pub fn tariff(prices: &[BigRational], rows: &[Mask]) -> Result<BigInt, &'static str> {
    if !(1..=MAX_SITES).contains(&prices.len())
        || prices.iter().any(|p| p < &BigRational::one())
        || rows.iter().any(|&r| r == 0 || r >> prices.len() != 0)
    {
        return Err("invalid tariff input");
    }
    if rows.is_empty() {
        return Ok(BigInt::one());
    }
    Ok(cover::tariff(prices, rows))
}

#[cfg(test)]
mod tests;

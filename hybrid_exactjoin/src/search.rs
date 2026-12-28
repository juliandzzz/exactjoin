use super::{Mask, Mode, Plan, Policy, Query, Schema, bits, leaves};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::Serialize;

#[derive(Default, Debug, Serialize)]
pub struct Stats {
    pub states: u64,
    pub splits: u64,
    /// Completed, unpruned calls to the tariff, before caching; excludes replay.
    pub atoms: u64,
    pub cap: u64,
    pub ordered: u64,
    pub twins: u64,
    pub leaf_closes: u64,
    pub binary_closes: u64,
    pub budget_stops: u64,
    pub rank_stops: u64,
    pub pin_stops: u64,
    pub pack_stops: u64,
}

#[derive(Debug)]
pub struct Answer {
    pub cost: BigRational,
    pub tree: Plan,
}

#[derive(Default)]
struct Reductions {
    ordered: Vec<(Mask, Mask)>,
    twins: Vec<(Mask, Mask)>,
}

fn swap(s: Mask, a: Mask, b: Mask) -> Mask {
    if (s & a == 0) != (s & b == 0) {
        s ^ a ^ b
    } else {
        s
    }
}

impl Query {
    fn reductions(&self) -> Reductions {
        let mut out = Reductions::default();
        let mut used = 0;
        let mut edges = self.edges.clone();
        edges.sort_unstable();
        for a in leaves(self.full) {
            for b in leaves(self.full).filter(|&b| b > a && self.pay[a] == self.pay[b]) {
                let mut changed: Vec<_> = edges.iter().map(|&s| swap(s, a, b)).collect();
                changed.sort_unstable();
                if changed != edges {
                    continue;
                }
                let mut less = false;
                let mut greater = false;
                for &s in &self.supports {
                    if s & a != 0 && s & b == 0 {
                        let old = &self.pay[s];
                        let new = &self.pay[s ^ a ^ b];
                        less |= old < new;
                        greater |= old > new;
                        if less && greater {
                            break;
                        }
                    }
                }
                if !less && !greater {
                    out.twins.push((a, b));
                } else if less != greater {
                    let neighbors = edges
                        .iter()
                        .filter(|&&e| e & a != 0)
                        .fold(0, |acc, &e| acc | (e ^ a));
                    if neighbors.is_power_of_two() && neighbors != b {
                        used |= a | b;
                        out.ordered.push(if less { (a, b) } else { (b, a) });
                    }
                }
            }
        }
        // A symmetry must preserve the restricted recurrence as well as C.
        out.twins.retain(|&(a, b)| (a | b) & used == 0);
        out
    }

    fn seed(&self) -> (BigInt, Plan) {
        let mut s = *self
            .supports
            .iter()
            .filter(|s| s.count_ones() == 2)
            .min_by_key(|&&s| &self.pay[s])
            .expect("connected pair");
        let mut tree = Plan::Join(bits(s).map(Plan::Leaf).collect());
        let mut total = self.pay[s].clone();
        while s != self.full {
            let next = leaves(self.full ^ s)
                .map(|b| s | b)
                .filter(|&t| !self.price[t].is_zero())
                .min_by_key(|&t| &self.pay[t])
                .expect("connected extension");
            tree = Plan::Join(vec![tree, Plan::Leaf((s ^ next).trailing_zeros() as usize)]);
            s = next;
            total += &self.pay[s];
        }
        (total, tree)
    }
}
/// One minimum-cost plan strictly below `cap`, or `None` if impossible.
/// Cutoffs operate in exact integer ticks, including caps between ticks.
pub fn solve(
    q: &Query,
    policy: Policy,
    mode: Mode,
    cap: Option<&BigRational>,
) -> (Option<Answer>, Stats) {
    let mut stats = Stats::default();
    if q.full == 1 {
        let answer = cap
            .is_none_or(|u| u > &BigRational::zero())
            .then(|| Answer {
                cost: BigRational::zero(),
                tree: Plan::Leaf(0),
            });
        return (answer, stats);
    }
    let (seed, fallback) = q.seed();
    let limit = cap.map_or_else(|| seed.clone(), |u| q.threshold(u).min(seed.clone()));
    let room = &limit - q.output_ticks(q.full);
    let reductions = q.reductions();
    let mut memo: Vec<Option<Entry>> = (0..=q.full).map(|_| None).collect();
    for b in leaves(q.full) {
        memo[b] = Some(Entry {
            cost: BigInt::zero(),
            path: Path::Leaf,
        });
    }
    // Inclusive lower envelope survives even a skipped state. Every connected
    // proper child occurs in some connected single-site deletion.
    let mut floor = vec![limit; q.full + 1];
    for s in q.nonleaves() {
        let best = if s == q.full {
            room.clone()
        } else {
            &room - q.output_ticks(s)
        };
        let child_min = leaves(s).map(|b| &floor[s ^ b]).min().unwrap().clone();
        floor[s].clone_from(&child_min);
        let eligible = mode != Mode::Binary && s.count_ones() >= 3 && q.rank(s) > 0;
        if best <= BigInt::zero()
            || s.count_ones() >= 3 && child_min >= best && (!eligible || !q.admits_leaf_atom(&best))
        {
            stats.cap += 1;
            continue;
        }
        if reductions
            .ordered
            .iter()
            .any(|&(a, b)| s & b != 0 && s & a == 0)
        {
            stats.ordered += 1;
            continue;
        }
        if let Some(&(a, b)) = reductions
            .twins
            .iter()
            .find(|&&(a, b)| s & b != 0 && s & a == 0)
        {
            stats.twins += 1;
            let old = s ^ a ^ b;
            if let Some(entry) = &memo[old] {
                if entry.cost < floor[s] {
                    floor[s].clone_from(&entry.cost);
                }
                memo[s] = Some(Entry {
                    cost: entry.cost.clone(),
                    path: Path::Orbit(old),
                });
            }
            continue;
        }
        let state = State {
            q,
            schema: q.schema(policy),
            stats: &mut stats,
            best,
            witness: Vec::new(),
            blocks: Vec::new(),
        };
        if let Some(entry) = state.optimize(
            s,
            &memo,
            child_min,
            if eligible { mode } else { Mode::Binary },
        ) {
            if entry.cost < floor[s] {
                floor[s].clone_from(&entry.cost);
            }
            memo[s] = Some(entry);
        }
    }
    let (ticks, tree) = if let Some(root) = &memo[q.full] {
        (root.cost.clone(), reconstruct(&memo, q.full))
    } else {
        (seed, fallback)
    };
    let cost = q.units(ticks);
    if cap.is_some_and(|u| &cost >= u) {
        return (None, stats);
    }
    assert_eq!(
        q.replay(&tree, policy, mode).as_ref(),
        Some(&cost),
        "invalid optimizer witness"
    );
    (Some(Answer { cost, tree }), stats)
}

impl Query {
    fn pinned(&self, blocks: &[Mask], schema: &[Schema], left: Mask) -> BigInt {
        let mut visible = 0;
        let mut multiple = 0;
        for &b in blocks {
            multiple |= visible & schema[b];
            visible |= schema[b];
        }
        let private = visible & !(multiple | self.keep[left]);
        let mut bound = BigRational::one();
        for &b in blocks {
            if schema[b] & private != 0 {
                multiply(&mut bound, &self.price[b]);
            }
        }
        ceil_ticks(&bound, &self.scale)
    }

    fn packed_work(
        &self,
        blocks: &[Mask],
        schema: &[Schema],
        budget: &BigInt,
        stats: &mut Stats,
    ) -> Option<BigInt> {
        let mut rows = self.rows(blocks, schema);
        rows.sort_unstable_by_key(|r| (r.count_ones(), *r));
        let mut used = 0;
        let mut bound = BigRational::one();
        for &r in &rows {
            if r & used == 0 {
                used |= r;
                let b = bits(r)
                    .map(|i| blocks[i])
                    .min_by_key(|&b| &self.pay[b])
                    .unwrap();
                multiply(&mut bound, &self.price[b]);
                if ceil_ticks(&bound, &self.scale) >= *budget {
                    stats.pack_stops += 1;
                    return None;
                }
            }
        }
        stats.atoms += 1;
        Some(self.work(blocks, &rows))
    }
}

fn multiply(acc: &mut BigRational, x: &BigRational) {
    if x.is_integer() && acc.is_integer() {
        *acc = BigRational::from_integer(acc.numer() * x.numer());
    } else {
        *acc *= x;
    }
}

fn ceil_ticks(x: &BigRational, scale: &BigInt) -> BigInt {
    if x.is_integer() {
        x.numer() * scale
    } else {
        x.numer().div_ceil(x.denom()) * scale
    }
}

struct Entry {
    cost: BigInt,
    path: Path,
}
enum Path {
    Leaf,
    Join(Vec<Mask>),
    Orbit(Mask),
}

fn reconstruct(memo: &[Option<Entry>], s: Mask) -> Plan {
    match &memo[s].as_ref().unwrap().path {
        Path::Leaf => Plan::Leaf(s.trailing_zeros() as usize),
        Path::Join(blocks) => Plan::Join(blocks.iter().map(|&b| reconstruct(memo, b)).collect()),
        Path::Orbit(old) => {
            let mut tree = reconstruct(memo, *old);
            rename(
                &mut tree,
                (old & !s).trailing_zeros() as usize,
                (s & !old).trailing_zeros() as usize,
            );
            tree
        }
    }
}

fn rename(plan: &mut Plan, from: usize, to: usize) {
    match plan {
        Plan::Leaf(i) => {
            if *i == from {
                *i = to;
            }
        }
        Plan::Join(children) => {
            for child in children {
                rename(child, from, to);
            }
        }
    }
}

struct State<'a> {
    q: &'a Query,
    schema: &'a [Schema],
    stats: &'a mut Stats,
    best: BigInt,
    witness: Vec<Mask>,
    blocks: Vec<Mask>,
}

impl State<'_> {
    fn optimize(
        mut self,
        s: Mask,
        memo: &[Option<Entry>],
        child_min: BigInt,
        mode: Mode,
    ) -> Option<Entry> {
        let q = self.q;
        self.stats.states += 1;
        if mode != Mode::Binary && q.admits_leaf_atom(&self.best) {
            let blocks: Vec<_> = leaves(s).collect();
            if let Some(work) = q.packed_work(&blocks, self.schema, &self.best, self.stats)
                && work < self.best
            {
                self.best = work;
                self.witness = blocks;
                if self.best <= child_min {
                    self.stats.leaf_closes += 1;
                }
            }
        }
        let nested = mode == Mode::Nested;
        let atom_floor = q.atom_floor(&child_min);
        let mut candidates = Vec::new();
        if s.count_ones() == 2 || child_min < self.best {
            let half = s & (s - 1);
            let mut x = half;
            while x != 0 {
                let y = s ^ x;
                if let (Some(a), Some(b)) = (&memo[x], &memo[y]) {
                    self.stats.splits += 1;
                    let total = &a.cost + &b.cost;
                    if total < self.best {
                        self.best = total;
                        self.witness.clear();
                        self.witness.extend([x, y]);
                    }
                }
                // An atom child need not have a connected complement.
                if nested && atom_floor < self.best {
                    for b in [x, y] {
                        if !b.is_power_of_two()
                            && let Some(entry) = &memo[b]
                            && q.atom_floor(&entry.cost) < self.best
                        {
                            candidates.push((&entry.cost, b));
                        }
                    }
                }
                x = (x - 1) & half;
            }
        }
        if nested {
            if self.best <= atom_floor {
                if self.witness.len() == 2 {
                    self.stats.binary_closes += 1;
                }
            } else {
                candidates.sort_unstable();
                self.extend(&candidates, s, &BigInt::zero(), q.rank(s));
            }
        }
        (!self.witness.is_empty()).then(|| Entry {
            cost: q.output_ticks(s) + self.best,
            path: Path::Join(self.witness),
        })
    }

    fn extend(
        &mut self,
        choices: &[(&BigInt, Mask)],
        remaining: Mask,
        paid: &BigInt,
        cycles: usize,
    ) {
        let q = self.q;
        for (i, &(price, b)) in choices.iter().enumerate() {
            let total = paid + price;
            if q.atom_floor(&total) >= self.best {
                self.stats.budget_stops += 1;
                break;
            }
            if b & remaining != b {
                continue;
            }
            let left = remaining ^ b;
            let arity = self.blocks.len() + 1 + left.count_ones() as usize;
            if arity < 3 {
                continue;
            }
            if q.rank(b) >= cycles {
                self.stats.rank_stops += 1;
                continue;
            }
            self.blocks.push(b);
            let budget = &self.best - &total;
            if q.pinned(&self.blocks, self.schema, left) >= budget {
                self.stats.pin_stops += 1;
            } else {
                let fixed = self.blocks.len();
                self.blocks.extend(leaves(left));
                if let Some(work) = q.packed_work(&self.blocks, self.schema, &budget, self.stats)
                    && work < budget
                {
                    self.best = &total + work;
                    self.witness.clone_from(&self.blocks);
                }
                self.blocks.truncate(fixed);
                // Row packing ruled out only this leaf completion, not descendants.
                if left.count_ones() >= 2 && arity > 3 {
                    self.extend(&choices[i + 1..], left, &total, cycles - q.rank(b));
                }
            }
            self.blocks.pop();
        }
    }
}

//! Compatible-cut relaxation for proper join costs on connected tree regions.

use std::ops::Range;

use num_bigint::BigUint;
use num_traits::ToPrimitive;

use super::cardinality::FactorizedTreeData;
use super::model::{full_mask, Mask, Rational};

const MAX_VERTICES: usize = Mask::BITS as usize;
const FRACTION_BITS: usize = 32;
const UNIT: u64 = 1 << FRACTION_BITS;
const INF: u128 = u128::MAX;
const TRIPLES: usize = 3;

pub(crate) fn proper_scaled(tree: &FactorizedTreeData, scale: &BigUint) -> Box<[BigUint]> {
    ShapeCharts::new(tree).proper_scaled_in(full_mask(tree.n), scale)
}

pub(crate) struct ClassBounds {
    pub proper: Box<[BigUint]>,
    pub at_least_two: Box<[BigUint]>,
    pub at_least_three: Box<[BigUint]>,
}

pub(crate) struct ShapeCharts {
    full: Mask,
    starts: Vec<usize>,
    parents: Vec<Option<usize>>,
    arcs: Vec<Arc>,
    bases: Vec<u64>,
    floor: u64,
    tails: Vec<u64>,
    cut_costs: Vec<u128>,
}

#[derive(Clone, Copy)]
struct Arc {
    to: usize,
    back: usize,
    q: u64,
    side: Mask,
    offset: usize,
    cached: Mask,
}

impl ShapeCharts {
    pub(crate) fn new(tree: &FactorizedTreeData) -> Self {
        let n = tree.n;
        assert!((1..=MAX_VERTICES).contains(&n));
        let full = full_mask(n);
        let mut starts = Vec::with_capacity(n + 1);
        starts.push(0);
        for neighbors in &tree.adj_q {
            starts.push(starts.last().unwrap() + neighbors.len());
        }
        let mut arcs = Vec::with_capacity(starts[n]);
        for (u, neighbors) in tree.adj_q.iter().enumerate() {
            for (v, q) in neighbors {
                let reverse = tree.adj_q[*v]
                    .iter()
                    .position(|(w, _)| *w == u)
                    .expect("reverse tree edge");
                arcs.push(Arc {
                    to: *v,
                    back: starts[*v] + reverse,
                    q: down(q),
                    side: 0,
                    offset: 0,
                    cached: 0,
                });
            }
        }
        let mut parents = vec![None; n];
        label_sides(0, None, full, &starts, &mut arcs, &mut parents);
        // Opposite sides of each edge partition the whole tree: n*(n-1) entries.
        let mut entries = 0;
        for arc in &mut arcs {
            arc.offset = entries;
            entries += arc.side.count_ones() as usize;
        }
        Self {
            full,
            starts,
            parents,
            arcs,
            bases: tree.raw_bases.iter().map(down).collect(),
            floor: tree.floor.as_ref().map_or(0, down),
            tails: vec![0; entries],
            cut_costs: vec![INF; cut_cells(n)],
        }
    }

    /// Entry k bounds non-root charges for every connected k-vertex plan within mask.
    pub(crate) fn proper_scaled_in(&mut self, mask: Mask, scale: &BigUint) -> Box<[BigUint]> {
        let n = self.compile_cuts(mask);
        let proper = proper_costs(n, &self.cut_costs);
        scale_costs(proper[..=n].iter().copied(), scale)
    }

    /// Condition on the minimum number of cherries; unreachable entries are zero.
    pub(crate) fn proper_by_class_in(&mut self, mask: Mask, scale: &BigUint) -> ClassBounds {
        let n = self.compile_cuts(mask);
        let conditioned = proper_by_cherries(n, &self.cut_costs);
        let chart = |minimum: usize| {
            scale_costs(
                conditioned[..=n]
                    .iter()
                    .map(|row| match *row[minimum..].iter().min().unwrap() {
                        INF => 0,
                        cost => cost,
                    }),
                scale,
            )
        };
        ClassBounds {
            proper: chart(0),
            at_least_two: chart(2),
            at_least_three: chart(TRIPLES),
        }
    }

    fn compile_cuts(&mut self, mask: Mask) -> usize {
        assert!(mask != 0 && mask & !self.full == 0, "invalid shape region");
        let n = mask.count_ones() as usize;
        let mut active = [0 as Mask; MAX_VERTICES];
        let mut cuts = [0; MAX_VERTICES - 1];
        let mut count = 0;
        let mut vertices = mask;
        while vertices != 0 {
            let u = vertices.trailing_zeros() as usize;
            vertices &= vertices - 1;
            let Some(slot) = self.parents[u] else {
                continue;
            };
            let Arc { to: v, back, .. } = self.arcs[slot];
            if mask & ((1 as Mask) << v) != 0 {
                active[u] |= (1 as Mask) << (slot - self.starts[u]);
                active[v] |= (1 as Mask) << (back - self.starts[v]);
                cuts[count] = slot;
                count += 1;
            }
        }
        assert_eq!(count, n - 1, "disconnected shape region");
        if n <= 2 {
            return n;
        }

        self.cut_costs[..cut_cells(n)].fill(INF);
        let mut scratch = [0; MAX_VERTICES];
        for &slot in &cuts[..count] {
            let Arc { to: v, back, .. } = self.arcs[slot];
            let u = self.arcs[back].to;
            let left = self.ensure_tail(slot, mask, &active, &mut scratch);
            let right = self.ensure_tail(back, mask, &active, &mut scratch);
            let (a, b) = scratch[..n].split_at_mut(left.len());
            child_charges(&self.tails[left], self.bases[u], self.floor, a);
            child_charges(&self.tails[right], self.bases[v], self.floor, b);
            record_cut(&mut self.cut_costs, n, a, b);
        }
        n
    }

    // A row is rooted at the source of slot, excluding the side reached through it.
    fn ensure_tail(
        &mut self,
        slot: usize,
        mask: Mask,
        active: &[Mask; MAX_VERTICES],
        scratch: &mut [u64; MAX_VERTICES],
    ) -> Range<usize> {
        let arc = self.arcs[slot];
        let side = mask & arc.side;
        let range = arc.offset..arc.offset + side.count_ones() as usize;
        if side == arc.cached {
            return range;
        }
        let root = self.arcs[arc.back].to;
        let start = self.starts[root];
        let mut neighbors = active[root] & !((1 as Mask) << (slot - start));
        self.tails[arc.offset] = UNIT;
        let mut len = 1;
        // Multiplication rounds down at each step, so keep the original adjacency order.
        while neighbors != 0 {
            let at = start + neighbors.trailing_zeros() as usize;
            neighbors &= neighbors - 1;
            let Arc { back, q, .. } = self.arcs[at];
            let branch = self.ensure_tail(back, mask, active, scratch);
            let end = arc.offset + len + branch.len();
            let (out, branch) = profile_pair(&mut self.tails, arc.offset..end, branch);
            extend_tail(out, len, branch, q, scratch);
            len = out.len();
        }
        debug_assert_eq!(range.len(), len);
        self.arcs[slot].cached = side;
        range
    }
}

fn label_sides(
    root: usize,
    parent: Option<usize>,
    full: Mask,
    starts: &[usize],
    arcs: &mut [Arc],
    parents: &mut [Option<usize>],
) -> Mask {
    parents[root] = parent;
    let mut side = (1 as Mask) << root;
    for slot in starts[root]..starts[root + 1] {
        if Some(slot) == parent {
            continue;
        }
        let Arc { to, back, .. } = arcs[slot];
        let child = label_sides(to, Some(back), full, starts, arcs, parents);
        arcs[back].side = child;
        arcs[slot].side = full ^ child;
        side |= child;
    }
    side
}

fn profile_pair(tails: &mut [u64], dst: Range<usize>, src: Range<usize>) -> (&mut [u64], &[u64]) {
    if dst.start < src.start {
        let (before, after) = tails.split_at_mut(src.start);
        (&mut before[dst], &after[..src.len()])
    } else {
        let (before, after) = tails.split_at_mut(dst.start);
        (&mut after[..dst.len()], &before[src])
    }
}

fn extend_tail(out: &mut [u64], len: usize, branch: &[u64], q: u64, scratch: &mut [u64]) {
    let total = out.len();
    let (prefix, growth) = out.split_at_mut(len);
    if len == 1 {
        for (entry, &b) in growth.iter_mut().zip(branch) {
            *entry = mul_down(q, b);
        }
    } else if branch.len() == 1 {
        // Descending writes leave every source entry untouched until it has been used.
        let mut next = &mut growth[0];
        *next = u64::MAX;
        for a in prefix.iter_mut().rev() {
            *next = (*next).min(mul_down(*a, q));
            next = a;
        }
    } else {
        let merged = &mut scratch[..total];
        merged[..len].copy_from_slice(prefix);
        merged[len..].fill(u64::MAX);
        for (j, &b) in branch.iter().enumerate() {
            let b = mul_down(q, b);
            for (entry, &a) in merged[j + 1..][..len].iter_mut().zip(prefix.iter()) {
                *entry = (*entry).min(mul_down(a, b));
            }
        }
        out.copy_from_slice(merged);
    }
}

fn child_charges(tail: &[u64], base: u64, floor: u64, charges: &mut [u64]) {
    // A singleton plan is free. Clamping a partial product would break contractions.
    charges[0] = 0;
    for (out, &raw) in charges[1..].iter_mut().zip(&tail[1..]) {
        *out = mul_down(base, raw).max(floor);
    }
}

// One row per smaller size i: columns j=i..=n-i, packed contiguously.
fn cut_cells(n: usize) -> usize {
    (n / 2) * (n - n / 2)
}

fn cut_row(n: usize, i: usize) -> usize {
    let row = i - 1;
    row * (n - row)
}

fn record_cut(costs: &mut [u128], n: usize, left: &[u64], right: &[u64]) {
    // Both child profiles must cross this same edge; only their sizes are symmetric.
    for (i, (&a, &b)) in left.iter().zip(right).enumerate() {
        let row = cut_row(n, i + 1);
        record_orientation(&mut costs[row..], a, &right[i..]);
        record_orientation(&mut costs[row + 1..], b, &left[i + 1..]);
    }
}

fn record_orientation(row: &mut [u128], a: u64, other: &[u64]) {
    let a = u128::from(a);
    for (entry, &b) in row[..other.len()].iter_mut().zip(other) {
        *entry = (*entry).min(a + u128::from(b));
    }
}

fn proper_costs(n: usize, cuts: &[u128]) -> [u128; MAX_VERTICES + 1] {
    let mut proper = [0; MAX_VERTICES + 1];
    for k in 3..=n {
        let mut best = INF;
        for i in 1..=k / 2 {
            let j = k - i;
            let charge = cuts[cut_row(n, i) + j - i];
            if charge != INF {
                // At most n - 2 non-root charges, each capped at u64::MAX.
                best = best.min(charge + proper[i] + proper[j]);
            }
        }
        debug_assert_ne!(best, INF);
        proper[k] = best;
    }
    proper
}

fn proper_by_cherries(n: usize, cuts: &[u128]) -> [[u128; TRIPLES + 1]; MAX_VERTICES + 1] {
    let mut proper = [[INF; TRIPLES + 1]; MAX_VERTICES + 1];
    proper[0][0] = 0;
    proper[1][0] = 0;
    proper[2][1] = 0;
    for k in 3..=n {
        let mut row = [INF; TRIPLES + 1];
        for i in 1..=k / 2 {
            let j = k - i;
            let charge = cuts[cut_row(n, i) + j - i];
            if charge == INF {
                continue;
            }
            for (a, &left) in proper[i].iter().enumerate().filter(|&(_, v)| *v != INF) {
                let partial = charge + left;
                for (b, &right) in proper[j].iter().enumerate().filter(|&(_, v)| *v != INF) {
                    let best = &mut row[(a + b).min(TRIPLES)];
                    *best = (*best).min(partial + right);
                }
            }
        }
        proper[k] = row;
    }
    proper
}

fn scale_costs(costs: impl Iterator<Item = u128>, scale: &BigUint) -> Box<[BigUint]> {
    costs
        .map(|cost| (BigUint::from(cost) * scale) >> FRACTION_BITS)
        .collect()
}

fn down(value: &Rational) -> u64 {
    ((&value.numerator << FRACTION_BITS) / &value.denominator)
        .to_u64()
        .unwrap_or(u64::MAX)
}

#[inline]
fn mul_down(a: u64, b: u64) -> u64 {
    u64::try_from((u128::from(a) * u128::from(b)) >> FRACTION_BITS).unwrap_or(u64::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::cardinality::{CardinalityOracle, FactorizedOracle};

    #[test]
    fn conditioned_charts_minimize_over_cherry_thresholds() {
        let edges: Vec<_> = (0..6).map(|u| [u, u + 1]).collect();
        for (factors, expected) in [
            (["1/2"; 6], [15u8, 19, 26]),
            (["8", "1/8", "8", "1/8", "8", "1/8"], [8, 8, 8]),
        ] {
            let (oracle, scale) = FactorizedOracle::new(
                &["1"; 7].map(str::to_owned),
                &edges,
                &factors.map(str::to_owned),
                None,
            )
            .unwrap();
            let mut charts = ShapeCharts::new(oracle.factorized_tree().unwrap());
            let mask = 0b1111110;
            let bounds = charts.proper_by_class_in(mask, &scale);
            let [ordinary, two, three] = expected.map(|cost| (&scale * cost) >> 4usize);
            assert_eq!(bounds.proper, charts.proper_scaled_in(mask, &scale));
            assert_eq!(bounds.proper[6], ordinary);
            assert_eq!(bounds.at_least_two[6], two);
            assert_eq!(bounds.at_least_three[6], three);
            assert_eq!(bounds.at_least_two[..4], [0u8; 4].map(BigUint::from));
            assert_eq!(bounds.at_least_three[..6], [0u8; 6].map(BigUint::from));
        }
    }

    #[test]
    fn charts_cover_top_bit_and_all_neighbor_slots() {
        let n = MAX_VERTICES;
        let top = n - 1;
        let edges: Vec<[usize; 2]> = (0..top).map(|v| [top, v]).collect();
        let (oracle, scale) = FactorizedOracle::new(
            &vec!["1".to_owned(); n],
            &edges,
            &vec!["1".to_owned(); top],
            None,
        )
        .unwrap();
        let mut charts = ShapeCharts::new(oracle.factorized_tree().unwrap());
        let full = full_mask(n);
        let top_bit = (1 as Mask) << top;
        for mask in [full, top_bit, top_bit | (0x5555_5555 as Mask), full] {
            let bounds = charts.proper_by_class_in(mask, &scale);
            for (k, proper) in bounds.proper.iter().enumerate() {
                assert_eq!(*proper, BigUint::from(k.saturating_sub(2)) * &scale);
                // A connected join on a star has at most one cherry.
                assert_eq!(bounds.at_least_two[k], BigUint::ZERO);
                assert_eq!(bounds.at_least_three[k], BigUint::ZERO);
            }
        }
    }
}
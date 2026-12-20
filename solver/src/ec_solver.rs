//! Exact, root-inclusive C_out for tied equivalence classes. Legality defaults to
//! the primal graph; an explicit subgraph can restrict cuts without changing prices.

use num_bigint::BigUint;
use std::collections::HashMap;
use std::time::{Duration, Instant};

type Mask = u128;
pub(crate) const MAX_RELS: usize = Mask::BITS as usize;
pub(crate) const MAX_RANK_SUM: usize = 256;
pub(crate) const MAX_TOPK: usize = 32;

// Child supports are canonical representatives, not necessarily disjoint:
// e.g. two identical leaves both use the first bit of their twin class.
struct Choice {
    cost: BigUint,
    left: Mask,
    right: Mask,
    i: usize,
    j: usize,
}

pub(crate) struct Repertoire {
    pub(crate) plans: usize,
    pub(crate) joins: Vec<(i32, i32, i32)>,
}

#[derive(Debug, PartialEq)]
pub(crate) enum Error {
    Invalid,
    Uncertified,
}

pub(crate) struct EcSolver {
    bases: Vec<Dyadic>,
    edges: Vec<Edge>,
    adjacency: Vec<Mask>,
    branches: Vec<Vec<Mask>>,
    explicit: bool,
    scale: u32,
    floor: BigUint,
    state_bytes: usize,
    twins: Vec<Mask>,
    k: usize,
    memo: HashMap<Mask, State>,
}

struct Edge {
    ports: Mask,
    factor: Dyadic,
}

struct State {
    raw: Dyadic,
    plans: Vec<Choice>,
}

#[path = "preprocess.rs"]
pub(crate) mod preprocess;

fn parse_graph(
    n: usize,
    offsets: &[u32],
    members: &[u32],
    factors: &[f64],
    explicit: Option<&[u8]>,
) -> Result<(Vec<Edge>, Vec<Mask>), Error> {
    let m = factors.len();
    if !(2..=MAX_RELS).contains(&n)
        || offsets.len() != m + 1
        || offsets[0] != 0
        || offsets[m] as usize != members.len()
    {
        return Err(Error::Invalid);
    }
    let mut adjacency = vec![0; n];
    let mut edges = Vec::with_capacity(m);
    for (pair, &value) in offsets.windows(2).zip(factors) {
        let row = members
            .get(pair[0] as usize..pair[1] as usize)
            .ok_or(Error::Invalid)?;
        if row.len() < 2 {
            return Err(Error::Invalid);
        }
        let mut ports = 0;
        for &v in row {
            if v as usize >= n || ports & (1u128 << v) != 0 {
                return Err(Error::Invalid);
            }
            ports |= 1u128 << v;
        }
        for &v in row {
            adjacency[v as usize] |= ports ^ (1u128 << v);
        }
        edges.push(Edge {
            ports,
            factor: Dyadic::new(value)?,
        });
    }
    if let Some(matrix) = explicit {
        if matrix.len() != n * n {
            return Err(Error::Invalid);
        }
        for (i, row) in matrix.chunks_exact(n).enumerate() {
            let mut mask = 0;
            for (j, &entry) in row.iter().enumerate() {
                if entry > 1 || entry != matrix[j * n + i] {
                    return Err(Error::Invalid);
                }
                mask |= Mask::from(entry) << j;
            }
            if mask & !adjacency[i] != 0 {
                return Err(Error::Invalid);
            }
            adjacency[i] = mask;
        }
    }
    if !connected(full(n), &adjacency) {
        return Err(Error::Invalid);
    }
    Ok((edges, adjacency))
}

impl EcSolver {
    pub(crate) fn new(
        offsets: &[u32],
        members: &[u32],
        bases: &[f64],
        factors: &[f64],
        floor: f64,
        explicit: Option<&[u8]>,
    ) -> Result<Self, Error> {
        let n = bases.len();
        let (edges, adjacency) = parse_graph(n, offsets, members, factors, explicit)?;
        let bases: Vec<_> = bases
            .iter()
            .copied()
            .map(Dyadic::new)
            .collect::<Result<_, _>>()?;
        let floor = Dyadic::new(floor)?;
        let rank_sum = members.len() - factors.len();
        let tree = rank_sum == n - 1;
        if rank_sum > MAX_RANK_SUM || (!tree && n > 20) {
            return Err(Error::Uncertified);
        }

        // Every raw denominator divides 2^scale: each EC occurs at most rank-1
        // times. Only additive costs use this common denominator.
        let mut scale = bases.iter().map(|b| b.shift).sum::<u32>();
        let mut bits = bases.iter().map(|b| b.num.bits()).sum::<u64>();
        for e in &edges {
            let power = e.ports.count_ones() - 1;
            scale += power * e.factor.shift;
            bits += u64::from(power) * e.factor.num.bits();
        }
        scale = scale.max(floor.shift);
        // Bound exponential growth even with a disabled timeout. Charge for the
        // map slot, allocations, and both worst-case integer payloads per state.
        let state_bytes =
            256 + (2 * bits.max(floor.num.bits()) as usize + scale as usize).div_ceil(8);
        let branches = if tree {
            port_branches(n, &edges)
        } else {
            Vec::new()
        };
        Ok(Self {
            bases,
            edges,
            adjacency,
            branches,
            explicit: explicit.is_some(),
            scale,
            floor: floor.scaled(scale),
            state_bytes,
            twins: Vec::new(),
            k: 1,
            memo: HashMap::new(),
        })
    }

    pub(crate) fn engine_id(&self) -> i32 {
        if self.branches.is_empty() {
            11
        } else {
            10
        }
    }

    pub(crate) fn solve_topk(
        &mut self,
        k: usize,
        colors: Option<&[u32]>,
        start: Instant,
        timeout: Option<Duration>,
    ) -> Result<Repertoire, Error> {
        let n = self.bases.len();
        if !(1..=MAX_TOPK).contains(&k) || colors.is_some_and(|c| c.len() != n) {
            return Err(Error::Invalid);
        }
        let mut budget = Budget {
            start,
            timeout,
            ticks: 0,
        };
        self.memo.clear();
        self.k = k;
        self.twins.clear();
        if k > 1 {
            self.find_twins(colors);
        }
        let root = full(n);
        self.visit(root, &mut budget)?;
        let plans = self.memo[&root].plans.len();
        let mut cuts = Vec::with_capacity(plans * (n - 1));
        for rank in 0..plans {
            self.emit(root, rank, &mut cuts);
        }
        // All alternatives for a support must finish before PG costs a parent.
        // Preserve the original postorder (including orientation) for K=1.
        if plans > 1 {
            cuts.sort_by_key(|&(s, _, _)| (s.count_ones(), s));
        }
        let mut ids = HashMap::new();
        let mut seen = std::collections::HashSet::new();
        let mut joins = Vec::new();
        for (s, l, r) in cuts {
            if seen.insert((s, l.min(r))) {
                let next = (n + ids.len()) as i32;
                let parent = *ids.entry(s).or_insert(next);
                let id = |m: Mask| {
                    if m.is_power_of_two() {
                        index(m) as i32
                    } else {
                        ids[&m]
                    }
                };
                joins.push((id(l), id(r), parent));
            }
        }
        budget.check()?;
        Ok(Repertoire { plans, joins })
    }

    // A transposition must preserve the complete weighted EC multiset (not
    // just primal adjacency), legality and caller-provided physical colors.
    // Such transpositions generate independent symmetric groups.
    fn find_twins(&mut self, colors: Option<&[u32]>) {
        let mut weights = HashMap::new();
        for e in &self.edges {
            *weights.entry((e.ports, &e.factor)).or_insert(0usize) += 1;
        }
        let mut remaining = full(self.bases.len());
        while remaining != 0 {
            let u = index(remaining);
            let mut class = 1 << u;
            remaining ^= class;
            let mut others = remaining;
            while others != 0 {
                let v = index(others);
                others &= others - 1;
                let pair = (1 << u) | (1 << v);
                if self.bases[u] == self.bases[v]
                    && colors.is_none_or(|c| c[u] == c[v])
                    && (self.adjacency[u] ^ self.adjacency[v]) & !pair == 0
                    && weights.iter().all(|(&(ports, f), count)| {
                        (ports & pair).count_ones() != 1
                            || weights.get(&(ports ^ pair, f)) == Some(count)
                    })
                {
                    class |= 1 << v;
                }
            }
            if !class.is_power_of_two() {
                self.twins.push(class);
                remaining &= !class;
            }
        }
    }

    // Move the selected multiplicity of each color to its first available
    // aliases. Full availability canonicalizes; a real support lifts back.
    fn relabel(&self, mut s: Mask, available: Mask) -> Mask {
        for &class in &self.twins {
            let mut choices = class & available;
            let count = (s & class).count_ones();
            s &= !class;
            for _ in 0..count {
                s |= choices.isolate_lowest_one();
                choices &= choices - 1;
            }
        }
        s
    }

    fn visit(&mut self, s: Mask, budget: &mut Budget) -> Result<(), Error> {
        if self.memo.contains_key(&s) {
            return Ok(());
        }
        let state = if s.is_power_of_two() {
            State {
                raw: self.bases[index(s)].clone(),
                plans: vec![Choice {
                    cost: BigUint::ZERO,
                    left: 0,
                    right: 0,
                    i: 0,
                    j: 0,
                }],
            }
        } else {
            let mut pending = Vec::with_capacity(self.k);
            let twins = self.twins.clone();
            if self.branches.is_empty() {
                for left in parts(s, &twins) {
                    budget.tick()?;
                    if connected(left, &self.adjacency) && connected(s ^ left, &self.adjacency) {
                        self.consider(s, left, budget, &mut pending)?;
                    }
                }
            } else {
                // Deleting the unique crossing EC leaves disjoint components.
                // The entire visible wing of each port must stay with that port.
                for j in 0..self.edges.len() {
                    let visible = s & self.edges[j].ports;
                    for part in parts(visible, &twins) {
                        budget.tick()?;
                        if self.explicit
                            && (!connected(part, &self.adjacency)
                                || !connected(visible ^ part, &self.adjacency))
                        {
                            continue;
                        }
                        let mut left = 0;
                        let mut ports = part;
                        while ports != 0 {
                            left |= self.branches[j][index(ports)];
                            ports &= ports - 1;
                        }
                        self.consider(s, left & s, budget, &mut pending)?;
                    }
                }
            }
            // The product depends only on S, never on a clamped child cost.
            let first = pending.last().ok_or(Error::Invalid)?;
            let left = self.relabel(first.left, s);
            let right = s ^ left;
            let mut raw = self.memo[&first.left].raw.clone();
            raw.multiply(&self.memo[&first.right].raw);
            for edge in &self.edges {
                if edge.ports & left != 0 && edge.ports & right != 0 {
                    raw.multiply(&edge.factor);
                }
            }
            let scaled = raw.scaled(self.scale);
            let charge = (&scaled).max(&self.floor);
            let mut plans = Vec::with_capacity(self.k);
            // Merge sorted Cartesian sums lazily. Each row introduces its
            // successor once; equal child orbits need only the j <= i triangle.
            while let Some(mut choice) = pending.pop() {
                let Choice {
                    left, right, i, j, ..
                } = choice;
                choice.cost += charge;
                plans.push(choice);
                if plans.len() == self.k {
                    break;
                }
                budget.tick()?;
                if j == 0 {
                    self.enqueue(&mut pending, left, right, i + 1, 0);
                }
                if left != right || j < i {
                    self.enqueue(&mut pending, left, right, i, j + 1);
                }
            }
            State { raw, plans }
        };
        if self.memo.len() >= (128 << 20) / (self.state_bytes * self.k) {
            return Err(Error::Uncertified);
        }
        self.memo.insert(s, state);
        Ok(())
    }

    fn consider(
        &mut self,
        s: Mask,
        left: Mask,
        budget: &mut Budget,
        pending: &mut Vec<Choice>,
    ) -> Result<(), Error> {
        let right = self.relabel(s ^ left, Mask::MAX);
        let left = self.relabel(left, Mask::MAX);
        if !self.twins.is_empty()
            && pending
                .iter()
                .any(|c| (c.left, c.right) == (left, right) || (c.left, c.right) == (right, left))
        {
            return Ok(());
        }
        self.visit(left, budget)?;
        self.visit(right, budget)?;
        self.enqueue(pending, left, right, 0, 0);
        Ok(())
    }

    // Keep at most K distinct cut minima: every discarded cut already
    // loses to K different orbits, and descendants cannot be cheaper.
    fn enqueue(&self, pending: &mut Vec<Choice>, left: Mask, right: Mask, i: usize, j: usize) {
        let (Some(a), Some(b)) = (
            self.memo[&left].plans.get(i),
            self.memo[&right].plans.get(j),
        ) else {
            return;
        };
        let cost = &a.cost + &b.cost;
        if pending.len() == self.k {
            if cost >= pending[0].cost {
                return;
            }
            pending.remove(0);
        }
        let pos = pending.partition_point(|p| p.cost > cost);
        pending.insert(
            pos,
            Choice {
                cost,
                left,
                right,
                i,
                j,
            },
        );
    }

    fn emit(&self, s: Mask, rank: usize, cuts: &mut Vec<(Mask, Mask, Mask)>) {
        if s.is_power_of_two() {
            return;
        }
        let choice = &self.memo[&self.relabel(s, Mask::MAX)].plans[rank];
        let left = self.relabel(choice.left, s);
        self.emit(left, choice.i, cuts);
        self.emit(s ^ left, choice.j, cuts);
        cuts.push((s, left, s ^ left));
    }
}

fn full(n: usize) -> Mask {
    Mask::MAX >> (MAX_RELS - n)
}

fn index(mask: Mask) -> usize {
    mask.trailing_zeros() as usize
}

// Fix the least port on the right. Within a twin class enumerate counts,
// not labeled subsets: decrement one digit of a mixed-radix counter.
fn parts(mask: Mask, twins: &[Mask]) -> impl Iterator<Item = Mask> + '_ {
    let rest = mask & mask.wrapping_sub(1);
    std::iter::successors(Some(rest).filter(|&x| x != 0), move |&x| {
        let mut next = (x - 1) & rest;
        for &class in twins {
            let group = class & rest;
            if group == 0 {
                continue;
            }
            let digit = group.isolate_lowest_one();
            let pivot = x.isolate_lowest_one();
            if digit < pivot {
                next |= group;
            } else if digit == pivot {
                next = (next & !group) | ((x & group) ^ (x & group).isolate_highest_one());
            }
        }
        (next != 0).then_some(next)
    })
}

fn connected(mask: Mask, adjacency: &[Mask]) -> bool {
    let mut reached = mask.isolate_lowest_one();
    let mut work = reached;
    while work != 0 {
        let more = adjacency[index(work)] & mask & !reached;
        reached |= more;
        work = (work & (work - 1)) | more;
    }
    reached == mask
}

fn port_branches(n: usize, edges: &[Edge]) -> Vec<Vec<Mask>> {
    let mut branches = vec![vec![0; n]; edges.len()];
    for (j, edge) in edges.iter().enumerate() {
        let mut ports = edge.ports;
        while ports != 0 {
            let mut reached = ports.isolate_lowest_one();
            loop {
                let prev = reached;
                for (k, other) in edges.iter().enumerate() {
                    if k != j && other.ports & reached != 0 {
                        reached |= other.ports;
                    }
                }
                if prev == reached {
                    break;
                }
            }
            branches[j][index(ports)] = reached;
            ports &= ports - 1;
        }
    }
    branches
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Dyadic {
    num: BigUint,
    shift: u32,
}

impl Dyadic {
    fn new(val: f64) -> Result<Self, Error> {
        if !val.is_finite() || val < 0.0 {
            return Err(Error::Invalid);
        }
        if val == 0.0 {
            return Ok(Self {
                num: BigUint::ZERO,
                shift: 0,
            });
        }
        // Subnormals lack the hidden bit and share the smallest normal exponent.
        let bits = val.to_bits();
        let exponent = (bits >> 52) as i32;
        let fraction = bits & ((1u64 << 52) - 1);
        let significand = if exponent == 0 {
            fraction
        } else {
            fraction | (1 << 52)
        };
        let twos = significand.trailing_zeros();
        let power = exponent.max(1) - 1023 - 52 + twos as i32;
        Ok(Self {
            num: BigUint::from(significand >> twos) << power.max(0) as u32,
            shift: power.min(0).unsigned_abs(),
        })
    }

    fn multiply(&mut self, rhs: &Self) {
        self.num *= &rhs.num;
        self.shift += rhs.shift;
    }

    fn scaled(&self, scale: u32) -> BigUint {
        &self.num << (scale - self.shift)
    }
}

struct Budget {
    start: Instant,
    timeout: Option<Duration>,
    ticks: u8,
}

impl Budget {
    fn tick(&mut self) -> Result<(), Error> {
        self.ticks = self.ticks.wrapping_add(1);
        if self.ticks == 0 {
            self.check()?;
        }
        Ok(())
    }

    fn check(&self) -> Result<(), Error> {
        if self.timeout.is_some_and(|t| self.start.elapsed() >= t) {
            return Err(Error::Uncertified);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn topology(a: &str, b: &str) -> String {
        format!("({},{})", a.min(b), a.max(b))
    }

    // Independent labeled enumeration: no port decomposition, twin pruning,
    // ranked recurrence, or incremental propagation of cardinalities.
    fn brute(s: &EcSolver, support: Mask, labels: &[u32]) -> Vec<(String, BigUint)> {
        if support.is_power_of_two() {
            return vec![(labels[index(support)].to_string(), BigUint::ZERO)];
        }
        let mut raw = Dyadic::new(1.).unwrap();
        for (v, b) in s.bases.iter().enumerate() {
            if support & (1 << v) != 0 {
                raw.multiply(b);
            }
        }
        for edge in &s.edges {
            for _ in 1..(support & edge.ports).count_ones() {
                raw.multiply(&edge.factor);
            }
        }
        let charge = raw.scaled(s.scale).max(s.floor.clone());
        let mut result = Vec::new();
        let mut a = (support - 1) & support;
        while a != 0 {
            let b = support ^ a;
            if a < b
                && s.adjacency
                    .iter()
                    .enumerate()
                    .any(|(v, neighbors)| a & (1 << v) != 0 && neighbors & b != 0)
            {
                let right = brute(s, b, labels);
                for (left, cost) in brute(s, a, labels) {
                    for (r, price) in &right {
                        result.push((topology(&left, r), &cost + price + &charge));
                    }
                }
            }
            a = (a - 1) & support;
        }
        result
    }

    fn assert_ranks(s: &mut EcSolver, labels: &[u32], colors: Option<&[u32]>) -> usize {
        let root = full(labels.len());
        let mut orbits = HashMap::new();
        for (tree, cost) in brute(s, root, labels) {
            if let Some(old) = orbits.insert(tree, cost.clone()) {
                assert_eq!(old, cost);
            }
        }
        let mut expected: Vec<_> = orbits.values().collect();
        expected.sort();
        for k in [1, 2, 5, 10, 32] {
            let dag = s.solve_topk(k, colors, Instant::now(), None).unwrap();
            assert_eq!(dag.plans, k.min(orbits.len()));
            let mut seen = std::collections::HashSet::new();
            let mut splits = std::collections::HashSet::new();
            for (rank, cost) in expected.iter().take(k).enumerate() {
                let mut cuts = Vec::new();
                s.emit(root, rank, &mut cuts);
                let mut keys: HashMap<Mask, _> = labels
                    .iter()
                    .enumerate()
                    .map(|(i, l)| (1 << i, l.to_string()))
                    .collect();
                for (parent, l, r) in cuts {
                    assert_eq!((l & r, l | r), (0, parent));
                    keys.insert(parent, topology(&keys[&l], &keys[&r]));
                    splits.insert((parent, l.min(r)));
                }
                assert!(seen.insert(keys[&root].clone()));
                assert_eq!(&orbits[&keys[&root]], *cost);
                assert_eq!(&s.memo[&root].plans[rank].cost, *cost);
            }
            let mut nodes: Vec<Mask> = (0..labels.len()).map(|i| 1 << i).collect();
            for (left, right, parent) in dag.joins {
                assert!(left < parent && right < parent);
                let (l, r) = (nodes[left as usize], nodes[right as usize]);
                assert!(splits.remove(&(l | r, l.min(r))));
                if parent as usize == nodes.len() {
                    nodes.push(l | r);
                } else {
                    assert_eq!(parent as usize, nodes.len() - 1);
                    assert_eq!(nodes.last(), Some(&(l | r)));
                }
            }
            assert_eq!(nodes.last(), Some(&root));
            assert!(splits.is_empty());
        }
        orbits.len()
    }

    #[test]
    fn z20_p3_equal_outputs_keep_both_physical_orbits() {
        let mut s = EcSolver::new(
            &[0, 2, 4],
            &[0, 1, 1, 2],
            &[1., 2., 2.],
            &[0.5, 0.25],
            0.,
            None,
        )
        .unwrap();
        assert_eq!(assert_ranks(&mut s, &[0, 1, 2], None), 2);
        for tree in &s.memo[&7].plans {
            assert_eq!(tree.cost, BigUint::from(3u8) << (s.scale - 1));
        }
        // Each cherry emits 1 and the root 1/2, but the paired inputs differ.
        let physical =
            |x: f64, y: f64, z: f64| (1.5 * x.min(y) + 0.5 * x.max(y) + z, x * y + x.min(y) + z);
        let prices = |a, b, c| {
            let (h, l) = physical(a, b, 1.);
            let (hh, ll) = physical(1., c, 0.5);
            (h + hh, l + ll)
        };
        assert_eq!(prices(1., 2., 2.), (6.5, 7.5));
        assert_eq!(prices(2., 2., 1.), (7.5, 9.5));
    }

    #[test]
    fn star_collapses_permutations_before_truncating_the_shortlist() {
        let offsets = [0, 2, 4, 6, 8, 10];
        let ports = [0, 1, 0, 2, 0, 3, 0, 4, 0, 5];
        let mut star = EcSolver::new(&offsets, &ports, &[4.; 6], &[0.5; 5], 1., None).unwrap();
        assert_eq!(assert_ranks(&mut star, &[0, 1, 1, 1, 1, 1], None), 1);
        let colors = [0, 1, 2, 1, 2, 1];
        assert_eq!(assert_ranks(&mut star, &colors, Some(&colors)), 10);
        let mut weighted = EcSolver::new(
            &offsets,
            &ports,
            &[4.; 6],
            &[0.5, 0.25, 0.5, 0.25, 0.5],
            1.,
            None,
        )
        .unwrap();
        assert_eq!(assert_ranks(&mut weighted, &colors, None), 10);
    }

    #[test]
    fn ranked_orbits_match_labeled_brute_force_on_mixed_and_cyclic_graphs() {
        let ports: Vec<_> = (0..7).collect();
        let mut clique = EcSolver::new(&[0, 7], &ports, &[2.; 7], &[0.75], 1., None).unwrap();
        assert_eq!(assert_ranks(&mut clique, &[0; 7], None), 11);
        let colors = [0, 1, 2, 1, 2, 0, 0];
        assert_ranks(&mut clique, &colors, Some(&colors));
        let mut cyclic = EcSolver::new(
            &[0, 3, 6, 8],
            &[0, 1, 2, 2, 3, 4, 4, 0],
            &[1., 2., 3., 5., 8.],
            &[0.125, 0.5, 0.25],
            1.,
            None,
        )
        .unwrap();
        assert_ranks(&mut cyclic, &[0, 1, 2, 3, 4], None);
        let mut path = EcSolver::new(
            &[0, 4],
            &[0, 1, 2, 3],
            &[2.; 4],
            &[0.25],
            1.,
            Some(&[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0]),
        )
        .unwrap();
        assert_eq!(assert_ranks(&mut path, &[0, 1, 2, 3], None), 5);
    }

    #[test]
    fn uniform_clique_visits_one_support_per_size() {
        let ports: Vec<_> = (0..32).collect();
        let mut s = EcSolver::new(&[0, 32], &ports, &[2.; 32], &[0.5], 1., None).unwrap();
        let dag = s.solve_topk(32, None, Instant::now(), None).unwrap();
        assert_eq!(dag.plans, 32);
        assert_eq!(s.memo.len(), 32);
        assert!(dag.joins.len() < 32 * 31);
    }

    fn dyadic_text(val: f64) -> Option<String> {
        let value = Dyadic::new(val).ok()?;
        Some(if value.shift == 0 {
            value.num.to_string()
        } else {
            format!("{}/{}", value.num, BigUint::from(1u8) << value.shift)
        })
    }

    #[test]
    fn dyadic_text_covers_binary64_extremes_and_rejects_invalid_factors() {
        assert_eq!(dyadic_text(-0.0).as_deref(), Some("0"));
        assert_eq!(dyadic_text(0.125).as_deref(), Some("1/8"));
        assert_eq!(dyadic_text(12.0).as_deref(), Some("12"));
        let one = BigUint::from(1u8);
        for (value, numerator, shift) in [
            (f64::from_bits(1), 1_u64, 1074_u32),
            (f64::from_bits(6), 3, 1073),
            (f64::MIN_POSITIVE, 1, 1022),
            (1e-300, 6_032_057_205_060_441, 1049),
        ] {
            assert_eq!(
                dyadic_text(value).unwrap(),
                format!("{numerator}/{}", &one << shift)
            );
        }
        let max = BigUint::from((1u64 << 53) - 1) << 971u32;
        assert_eq!(dyadic_text(f64::MAX).unwrap(), max.to_string());
        for val in [
            -1.0,
            -f64::from_bits(1),
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ] {
            assert!(dyadic_text(val).is_none());
        }
    }

    #[test]
    fn explicit_graph_must_be_a_connected_undirected_primal_subgraph() {
        for adj in [
            [0, 1, 1, 1, 0, 1, 1, 1, 0], // extra edge 0--2
            [0, 1, 0, 0, 0, 1, 0, 1, 0], // asymmetric
            [0, 0, 0, 0, 0, 1, 0, 1, 0], // disconnected
        ] {
            let result = EcSolver::new(
                &[0, 2, 4],
                &[0, 1, 1, 2],
                &[1.; 3],
                &[1.; 2],
                0.,
                Some(&adj),
            );
            assert!(matches!(result, Err(Error::Invalid)));
        }
    }

    #[test]
    fn port_masks_include_the_highest_supported_alias() {
        let members: Vec<_> = (0..128).collect();
        let mut s = EcSolver::new(&[0, 128], &members, &[1.; 128], &[1.], 0., None).unwrap();
        // Exercise the high port without enumerating the full 128-way clique.
        let mut budget = Budget {
            start: Instant::now(),
            timeout: None,
            ticks: 0,
        };
        let pair = (1u128 << 127) | 1;
        s.visit(pair, &mut budget).unwrap();
        assert_eq!(s.memo[&pair].plans[0].cost, BigUint::from(1u8));
    }

    #[test]
    fn floor_is_charged_at_every_join_but_never_propagated() {
        let mut s = EcSolver::new(
            &[0, 2, 4],
            &[0, 1, 1, 2],
            &[1., 1., 64.],
            &[0.0625, 1.],
            2.,
            None,
        )
        .unwrap();
        let plan = s.solve_topk(1, None, Instant::now(), None).unwrap();
        assert_eq!(s.engine_id(), 10);
        assert!(matches!(plan.joins[0], (1, 0, 3) | (0, 1, 3)));
        assert_eq!(s.memo[&7].plans[0].cost, BigUint::from(6u32) << s.scale);
    }

    #[test]
    fn cyclic_cut_counts_all_crossing_classes_once() {
        let mut s = EcSolver::new(
            &[0, 3, 5],
            &[0, 1, 2, 1, 2],
            &[8., 4., 4.],
            &[0.5, 0.25],
            0.,
            None,
        )
        .unwrap();
        let plan = s.solve_topk(1, None, Instant::now(), None).unwrap();
        assert_eq!(s.engine_id(), 11);
        // P(1,2)=2 and P(root)=8. The first cut crosses two ECs.
        assert!(matches!(plan.joins[0], (2, 1, 3) | (1, 2, 3)));
        assert_eq!(s.memo[&7].plans[0].cost, BigUint::from(10u32) << s.scale);
    }

    #[test]
    fn explicit_ports_can_forbid_the_cheapest_pair() {
        let mut s = EcSolver::new(
            &[0, 3],
            &[0, 1, 2],
            &[1., 10., 1.],
            &[1.],
            0.,
            Some(&[0, 1, 0, 1, 0, 1, 0, 1, 0]),
        )
        .unwrap();
        s.solve_topk(1, None, Instant::now(), None).unwrap();
        assert_eq!(s.memo[&7].plans[0].cost, BigUint::from(20u32));
        assert!(!s.memo.contains_key(&5));
    }

    #[test]
    fn tiny_difference_below_binary64_precision_is_decisive() {
        let d = 2.0_f64.powi(-51);
        let mut s = EcSolver::new(
            &[0, 2, 4],
            &[0, 1, 1, 2],
            &[1. + d, 1., 1.],
            &[1. - d, 1.],
            0.,
            None,
        )
        .unwrap();
        // 1 - d² rounds to 1 in binary64, but is strictly cheaper.
        let plan = s.solve_topk(1, None, Instant::now(), None).unwrap();
        assert!(matches!(plan.joins[0], (1, 0, 3) | (0, 1, 3)));
        assert!(matches!(
            s.solve_topk(2, None, Instant::now(), Some(Duration::ZERO)),
            Err(Error::Uncertified)
        ));
    }
}

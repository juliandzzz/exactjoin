//! Exact per-anchor prefixes around an unrestricted cyclic core.
//! Direct pendant leaves cannot preassemble. Deeper wings use positive, floor-free
//! products for block normalization; their result is certified if no cheaper plan
//! can preassemble a wing (see `docs/tracks/cyclic-cost.md`).

mod partitioned;
#[path = "cyclic_startup.rs"]
mod startup;

use super::cardinality::{CardinalityOracle, GeneralProduct};
use super::model::{Graph, JoinTree, Mask, PreparedCase, SearchDeadline};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::Zero;
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::HashMap;

const MAX_CORE_CUT_PROBES: u64 = 250_000;
const MAX_STATES: usize = 65_536;
const MAX_TRANSITIONS: usize = 500_000;

pub(crate) enum Outcome {
    Skipped,
    TimedOut,
    Certified { cost: BigUint, plan: JoinTree },
    Feasible { cost: BigUint, plan: JoinTree },
}

#[derive(Debug, Default, serde::Serialize)]
pub(crate) struct Stats {
    pub(crate) setup_cardinality_reads: u64,
    pub(crate) cardinality_reads: u64,
    pub(crate) states: u64,
    pub(crate) transitions: u64,
    pub(crate) core_cut_probes: u64,
    pub(crate) blocks: u64,
    pub(crate) startup_orders: u64,
}

pub(crate) fn solve<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    deadline: &mut SearchDeadline,
) -> Result<(Outcome, Stats), String> {
    run_with_mode(case, deadline, true)
}

#[cfg(test)]
pub(crate) fn solve_single_prefix<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    deadline: &mut SearchDeadline,
) -> Result<(Outcome, Stats), String> {
    run_with_mode(case, deadline, false)
}

fn run_with_mode<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    deadline: &mut SearchDeadline,
    allow_partitioned: bool,
) -> Result<(Outcome, Stats), String> {
    let mut attempt = Attempt {
        case,
        deadline,
        stats: Stats::default(),
    };
    let outcome = match attempt.run(allow_partitioned) {
        Ok(outcome) => outcome,
        Err(Stop::Skipped) if !attempt.deadline.reached_now() => Outcome::Skipped,
        Err(Stop::Skipped | Stop::TimedOut) => Outcome::TimedOut,
        Err(Stop::Error(message)) => return Err(message),
    };
    Ok((outcome, attempt.stats))
}

enum Stop {
    Skipped,
    TimedOut,
    Error(String),
}

impl From<String> for Stop {
    fn from(message: String) -> Self {
        Self::Error(message)
    }
}

struct Attempt<'a, O> {
    case: &'a PreparedCase<O>,
    deadline: &'a mut SearchDeadline,
    stats: Stats,
}

impl<'a, O: CardinalityOracle> Attempt<'a, O> {
    fn run(&mut self, allow_partitioned: bool) -> Result<Outcome, Stop> {
        self.check_time()?;
        let Some(product) = self.case.cyclic_product() else {
            return Err(Stop::Skipped);
        };
        let full = self.case.graph.full;
        let forest = Forest::peel(&self.case.graph);
        if forest.core == full || !fits_core_scan(forest.core) {
            return Err(Stop::Skipped);
        }
        let direct_leaf_product = forest.has_only_direct_leaves(full).then_some(product);
        if direct_leaf_product.is_none() && !self.case.floor_free_cyclic_product() {
            return Err(Stop::Skipped);
        }

        let full_card = self.setup_card(full)?.borrow().clone();
        // For deeper wings ASI needs positive multipliers, guaranteed by a positive raw root.
        if direct_leaf_product.is_none() && full_card.is_zero() {
            return Err(Stop::Skipped);
        }
        if allow_partitioned && direct_leaf_product.is_none() && forest.core.count_ones() <= 8 {
            if forest.large_domain() {
                if let Some(outcome) = self.startup_certificate(&forest, product, &full_card)? {
                    self.check_time()?;
                    return Ok(outcome);
                }
            }
            match self.partitioned(&forest) {
                Ok(outcome) => return Ok(outcome),
                Err(Stop::Skipped) => self.check_time()?,
                Err(other) => return Err(other),
            }
        }
        let full_card = &full_card;
        let (anchors, lightest_wing_edge) = self.normalize_anchors(&forest, direct_leaf_product)?;
        let (domains, state_count) = self.admit_domains(forest.core, &anchors)?;
        let mut entries = HashMap::with_capacity(state_count);
        for domain in &domains {
            self.solve_domain(domain, full_card, &mut entries)?;
        }
        self.check_time()?;

        // Equality suffices: every strictly cheaper plan avoids wing-only cherries.
        let certified =
            lightest_wing_edge.is_none_or(|edge| entries[&full].cost <= full_card + edge);
        let plan = reconstruct(&entries, full);
        let cost = entries
            .remove(&full)
            .expect("full prefix state was settled")
            .cost;
        self.check_time()?;
        Ok(if certified {
            Outcome::Certified { cost, plan }
        } else {
            Outcome::Feasible { cost, plan }
        })
    }

    fn normalize_anchors(
        &mut self,
        forest: &Forest,
        direct_leaf_product: Option<&GeneralProduct>,
    ) -> Result<(Vec<Anchor>, Option<BigUint>), Stop> {
        let mut anchors = Vec::new();
        let mut lightest_wing_edge = None;
        for v in vertices(forest.core).filter(|&v| forest.children[v] != 0) {
            let blocks = match direct_leaf_product {
                Some(product) => self.normalize_leaves(v, forest.children[v], product)?,
                None => self
                    .normalize_children(forest, v, &mut lightest_wing_edge)?
                    .into_iter()
                    .map(Block::from)
                    .collect(),
            };
            self.stats.blocks += blocks.len() as u64;
            let mut prefixes = Vec::with_capacity(blocks.len() + 1);
            prefixes.push(0);
            prefixes.extend(blocks.iter().scan(0, |prefix, block| {
                *prefix |= block.mask();
                Some(*prefix)
            }));
            anchors.push(Anchor {
                bit: bit(v),
                blocks,
                prefixes,
            });
        }
        Ok((anchors, lightest_wing_edge))
    }

    fn normalize_leaves(
        &mut self,
        anchor: usize,
        leaves: Mask,
        product: &GeneralProduct,
    ) -> Result<Vec<Block>, Stop> {
        let mut ranked = Vec::with_capacity(leaves.count_ones() as usize);
        for leaf in vertices(leaves) {
            self.poll()?;
            ranked.push((product.leaf_multiplier(anchor, leaf), leaf));
        }
        // Swapping inverted leaves on their anchor spine changes only supports containing
        // the first but not the second. Their raw products decrease, even across core joins,
        // so applying the same floor to each support preserves the exchange inequality.
        ranked.sort_by(|(a, _), (b, _)| {
            (&a.numerator * &b.denominator).cmp(&(&b.numerator * &a.denominator))
        });
        Ok(ranked
            .into_iter()
            .map(|(_, leaf)| Block::Leaf(leaf))
            .collect())
    }

    fn normalize_children(
        &mut self,
        forest: &Forest,
        v: usize,
        lightest_wing_edge: &mut Option<BigUint>,
    ) -> Result<Vec<AsiBlock>, Stop> {
        let mut blocks = Vec::new();
        if forest.children[v] == 0 {
            return Ok(blocks);
        }
        let parent = bit(v);
        let parent_card = self.setup_card(parent)?;
        let parent_card = parent_card.borrow();
        for child in vertices(forest.children[v]) {
            let mask = bit(child);
            let pair_card = self.setup_card(parent | mask)?;
            let pair_card = pair_card.borrow();
            if parent & forest.core == 0
                && lightest_wing_edge
                    .as_ref()
                    .is_none_or(|old| pair_card < old)
            {
                *lightest_wing_edge = Some(pair_card.clone());
            }
            let mut first = AsiBlock {
                mask,
                vertices: vec![child],
                effect: Effect::extension(pair_card, parent_card),
            };
            let mut descendants = self
                .normalize_children(forest, child, lightest_wing_edge)?
                .into_iter()
                .peekable();
            // Pool descendant inversions with their parent, then stably merge
            // sibling chains: equal-rank predecessors retain their order.
            while let Some(next) =
                descendants.next_if(|next| next.effect.rank_cmp(&first.effect) != Ordering::Greater)
            {
                first.mask |= next.mask;
                first.vertices.extend(next.vertices);
                first.effect.append(&next.effect);
            }
            blocks.push(first);
            blocks.extend(descendants);
        }
        blocks.sort_by(|a, b| a.effect.rank_cmp(&b.effect));
        Ok(blocks)
    }

    fn admit_domains<'b>(
        &mut self,
        core: Mask,
        anchors: &'b [Anchor],
    ) -> Result<(Vec<Domain<'b>>, usize), Stop> {
        let mut domains = Vec::new();
        let mut lifts = HashMap::new();
        let mut states_left = MAX_STATES;
        let mut transitions_left = MAX_TRANSITIONS;
        // Ascending actual masks ensure every proper core child is scheduled first.
        let mut subset: Mask = 0;
        while subset != core {
            self.poll()?;
            subset = subset.wrapping_sub(core) & core;
            if !self.case.graph.connected(subset) {
                continue;
            }
            let axes: Vec<_> = anchors.iter().filter(|a| a.bit & subset != 0).collect();
            let mut states = 1usize;
            let mut lift = subset;
            for axis in &axes {
                states = states
                    .checked_mul(axis.prefixes.len())
                    .filter(|&count| count <= states_left)
                    .ok_or(Stop::Skipped)?;
                lift |= axis.prefixes[axis.blocks.len()];
            }
            states_left = states_left.checked_sub(states).ok_or(Stop::Skipped)?;
            for axis in &axes {
                // Every state except the zero prefix on this axis has one block peel.
                let peels = states - states / axis.prefixes.len();
                transitions_left = transitions_left.checked_sub(peels).ok_or(Stop::Skipped)?;
            }
            let mut cut_lifts = Vec::new();
            let without_pivot = subset & (subset - 1);
            let mut left = without_pivot;
            while left != 0 {
                self.poll()?;
                self.stats.core_cut_probes += 1;
                if let Some(&cut_lift) = lifts.get(&left) {
                    // Both children connected implies crossing in a connected parent.
                    if lifts.contains_key(&(subset ^ left)) {
                        transitions_left =
                            transitions_left.checked_sub(states).ok_or(Stop::Skipped)?;
                        cut_lifts.push(cut_lift);
                    }
                }
                left = (left - 1) & without_pivot;
            }
            lifts.insert(subset, lift);
            domains.push(Domain {
                core: subset,
                axes,
                cut_lifts,
            });
        }
        self.check_time()?;
        Ok((domains, MAX_STATES - states_left))
    }

    fn solve_domain<'b>(
        &mut self,
        domain: &Domain<'b>,
        full_card: &BigUint,
        entries: &mut HashMap<Mask, Entry<'b>>,
    ) -> Result<(), Stop> {
        let mut offsets = vec![0; domain.axes.len()];
        let mut support = domain.core;
        // The mixed-radix odometer visits a shortened prefix before its extension.
        'states: loop {
            self.settle(domain, &offsets, support, full_card, entries)?;
            for (axis, offset) in domain.axes.iter().zip(&mut offsets) {
                support ^= axis.prefixes[*offset];
                *offset += 1;
                if *offset < axis.prefixes.len() {
                    support |= axis.prefixes[*offset];
                    continue 'states;
                }
                *offset = 0;
            }
            return Ok(());
        }
    }

    fn settle<'b>(
        &mut self,
        domain: &Domain<'b>,
        offsets: &[usize],
        support: Mask,
        full_card: &BigUint,
        entries: &mut HashMap<Mask, Entry<'b>>,
    ) -> Result<(), Stop> {
        self.poll()?;
        let card = if support == self.case.graph.full {
            full_card.clone()
        } else {
            self.stats.cardinality_reads += 1;
            self.case.card(support)?.borrow().clone()
        };
        let mut best = support
            .is_power_of_two()
            .then(|| (BigUint::zero(), Choice::Leaf));
        for (&axis, &offset) in domain
            .axes
            .iter()
            .zip(offsets)
            .filter(|&(_, &offset)| offset != 0)
        {
            self.poll()?;
            self.stats.transitions += 1;
            let block = &axis.blocks[offset - 1];
            let prior = &entries[&(support ^ block.mask())];
            relax(
                &mut best,
                block.extend_cost(prior, &card)?,
                Choice::Block(block),
            );
        }
        for &cut_lift in &domain.cut_lifts {
            self.poll()?;
            self.stats.transitions += 1;
            let left = support & cut_lift;
            let right = support ^ left;
            let cost = &entries[&left].cost + &entries[&right].cost + &card;
            relax(&mut best, cost, Choice::CoreCut(left));
        }
        let (cost, choice) =
            best.expect("non-singleton canonical state has a block peel or core cut");
        entries.insert(support, Entry { card, cost, choice });
        self.stats.states += 1;
        Ok(())
    }

    fn setup_card(&mut self, support: Mask) -> Result<O::Value<'a>, Stop> {
        self.check_time()?;
        self.stats.setup_cardinality_reads += 1;
        Ok(self.case.card(support)?)
    }

    fn check_time(&self) -> Result<(), Stop> {
        if self.deadline.reached_now() {
            return Err(Stop::TimedOut);
        }
        Ok(())
    }

    fn poll(&mut self) -> Result<(), Stop> {
        if self.deadline.expired() {
            return Err(Stop::TimedOut);
        }
        Ok(())
    }
}

struct Forest {
    core: Mask,
    children: Vec<Mask>,
}

impl Forest {
    fn peel(graph: &Graph) -> Self {
        let mut leaves = (0..graph.n)
            .filter(|&v| graph.adjacency[v].is_power_of_two())
            .fold(0, |mask, v| mask | bit(v));
        let mut core = graph.full;
        let mut children = vec![0; graph.n];
        // In a connected cyclic graph each removed leaf has one surviving parent.
        // The remaining 2-core keeps all cycles and the paths connecting them.
        while leaves != 0 {
            let v = leaves.trailing_zeros() as usize;
            let leaf = bit(v);
            leaves ^= leaf;
            let parent = (graph.adjacency[v] & core).trailing_zeros() as usize;
            children[parent] |= leaf;
            core ^= leaf;
            if (graph.adjacency[parent] & core).is_power_of_two() {
                leaves |= bit(parent);
            }
        }
        Self { core, children }
    }

    fn has_only_direct_leaves(&self, full: Mask) -> bool {
        vertices(full ^ self.core).all(|leaf| self.children[leaf] == 0)
    }
}

fn fits_core_scan(core: Mask) -> bool {
    let k = core.count_ones();
    // Over all core subsets, the number of oriented nonempty bipartitions with
    // the smallest vertex fixed to one side is (3^k - 2 * 2^k + 1) / 2.
    3u64.checked_pow(k)
        .is_some_and(|power| (power + 1 - 2 * (1u64 << k)) / 2 <= MAX_CORE_CUT_PROBES)
}

fn bit(v: usize) -> Mask {
    1 << v
}

fn vertices(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let v = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(v)
    })
}

struct Anchor {
    bit: Mask,
    blocks: Vec<Block>,
    prefixes: Vec<Mask>,
}

enum Block {
    Leaf(usize),
    Pooled(AsiBlock),
}

impl Block {
    fn mask(&self) -> Mask {
        match self {
            Self::Leaf(leaf) => bit(*leaf),
            Self::Pooled(block) => block.mask,
        }
    }

    fn vertices(&self) -> &[usize] {
        match self {
            Self::Leaf(leaf) => std::slice::from_ref(leaf),
            Self::Pooled(block) => &block.vertices,
        }
    }

    fn extend_cost(&self, prior: &Entry<'_>, card: &BigUint) -> Result<BigUint, Stop> {
        Ok(match self {
            Self::Leaf(_) => &prior.cost + card,
            Self::Pooled(block) => &prior.cost + block.effect.charge(&prior.card)?,
        })
    }
}

impl From<AsiBlock> for Block {
    fn from(block: AsiBlock) -> Self {
        match block.vertices.as_slice() {
            [leaf] => Self::Leaf(*leaf),
            _ => Self::Pooled(block),
        }
    }
}

struct AsiBlock {
    mask: Mask,
    vertices: Vec<usize>,
    effect: Effect,
}

// An incoming product x becomes x * multiplier / denominator, with total
// join cost x * weight / denominator for the sequence.
#[derive(Clone)]
struct Effect {
    multiplier: BigUint,
    weight: BigUint,
    denominator: BigUint,
}

impl Effect {
    fn extension(pair: &BigUint, parent: &BigUint) -> Self {
        let divisor = pair.gcd(parent);
        let multiplier = pair / &divisor;
        let denominator = parent / divisor;
        Self {
            weight: multiplier.clone(),
            multiplier,
            denominator,
        }
    }

    fn append(&mut self, next: &Self) {
        self.weight = &self.weight * &next.denominator + &self.multiplier * &next.weight;
        self.multiplier *= &next.multiplier;
        self.denominator *= &next.denominator;
    }

    fn rank_cmp(&self, other: &Self) -> Ordering {
        // Compare (multiplier - denominator) / weight without signed subtraction.
        let a = &self.multiplier * &other.weight + &other.denominator * &self.weight;
        let b = &other.multiplier * &self.weight + &self.denominator * &other.weight;
        a.cmp(&b)
    }

    fn charge(&self, prior: &BigUint) -> Result<BigUint, Stop> {
        // The common scale represents each intermediate support exactly.
        let (cost, remainder) = (prior * &self.weight).div_rem(&self.denominator);
        if !remainder.is_zero() {
            return Err(Stop::Error(
                "wing block cost is not integral in the common scale".into(),
            ));
        }
        Ok(cost)
    }
}

struct Domain<'a> {
    core: Mask,
    axes: Vec<&'a Anchor>,
    cut_lifts: Vec<Mask>,
}

enum Choice<'a> {
    Leaf,
    Block(&'a Block),
    CoreCut(Mask),
}

struct Entry<'a> {
    card: BigUint,
    cost: BigUint,
    choice: Choice<'a>,
}

fn relax<'a>(best: &mut Option<(BigUint, Choice<'a>)>, cost: BigUint, choice: Choice<'a>) {
    if best.as_ref().is_none_or(|(old, _)| &cost < old) {
        *best = Some((cost, choice));
    }
}

fn reconstruct(entries: &HashMap<Mask, Entry<'_>>, support: Mask) -> JoinTree {
    match entries[&support].choice {
        Choice::Leaf => JoinTree::Leaf(support.trailing_zeros() as usize),
        Choice::Block(block) => {
            let mut tree = reconstruct(entries, support ^ block.mask());
            for &v in block.vertices() {
                tree = JoinTree::Join(Box::new(tree), Box::new(JoinTree::Leaf(v)));
            }
            tree
        }
        Choice::CoreCut(left) => JoinTree::Join(
            Box::new(reconstruct(entries, left)),
            Box::new(reconstruct(entries, support ^ left)),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::super::cardinality::FactorizedOracle;
    use super::super::dpccp::run_dpccp;
    use super::super::model::{full_mask, validate_plan, InputCase, PreparedInput, Rational};
    use super::*;
    use std::time::{Duration, Instant};

    #[test]
    fn startup_bridge_covers_core_and_wing_cherries_but_declines_bushy_optima() {
        // Chorded 2-core with a branching wing. Try all three locations of a
        // cheap first cherry and a control where a balanced plan beats every LD.
        let edges = [
            [0, 1],
            [1, 2],
            [2, 0],
            [1, 3],
            [2, 3],
            [3, 4],
            [4, 5],
            [4, 6],
            [0, 7],
        ];
        for cheap in [Some(0), Some(5), Some(6), None] {
            let factors = edges
                .into_iter()
                .enumerate()
                .map(|(i, e)| {
                    let q = if Some(i) == cheap {
                        "1/1000000"
                    } else if cheap.is_some() && i < 5 {
                        "1/10"
                    } else {
                        "2"
                    };
                    (e, q)
                })
                .collect();
            let case = product(&["1"; 8], factors, None);
            let mut deadline = SearchDeadline::new(Instant::now(), None);
            let mut attempt = Attempt {
                case: &case,
                deadline: &mut deadline,
                stats: Stats::default(),
            };
            let result = attempt
                .startup_certificate(
                    &Forest::peel(&case.graph),
                    case.cyclic_product().unwrap(),
                    &case.card(case.graph.full).unwrap(),
                )
                .unwrap_or_else(|_| panic!("startup interrupted"));
            if cheap.is_none() {
                assert!(result.is_none());
                continue;
            }
            let Some(Outcome::Certified { cost, plan }) = result else {
                panic!("failed at {cheap:?}")
            };
            assert_eq!(cost, unrestricted(&case));
            assert_eq!(cost, validate_plan(&case, &plan).unwrap().scaled_cost);
        }
    }

    #[test]
    fn reversed_diamond_wings_reach_high_mask_bits() {
        for n in [20, 50, 64, 65, 100, 128]
            .into_iter()
            .filter(|&n| n <= Mask::BITS as usize)
        {
            let mut bases = vec!["1", "32", "16", "32"];
            let mut edges = vec![
                ([0, 1], "1/32"),
                ([1, 2], "1/16"),
                ([2, 0], "1/2"),
                ([1, 3], "1/16"),
                ([2, 3], "1/4"),
            ];
            let mut wing_charge = 0;
            while bases.len() < n {
                let v = bases.len();
                let (q, first, second) = if v % 4 == 0 {
                    (2, "1/32768", "1/131072")
                } else {
                    (4, "1/16384", "1/262144")
                };
                bases.push("65536");
                edges.push(([0, v], first));
                wing_charge += q;
                if bases.len() < n {
                    bases.push("65536");
                    edges.push(([v, v + 1], second));
                    wing_charge += 1;
                }
            }
            // Reverse the labels so the cyclic core occupies the highest bits.
            bases.reverse();
            for ([u, v], _) in &mut edges {
                *u = n - 1 - *u;
                *v = n - 1 - *v;
            }
            let case = product(&bases, edges, None);
            let forest = Forest::peel(&case.graph);
            assert_eq!(forest.core, full_mask(n) ^ full_mask(n - 4));
            let (cost, stats) = certified(&case);
            assert_eq!(cost, &case.scale * (7u32 + wing_charge) / 4u32, "n={n}");
            assert_eq!(stats.blocks, ((n - 4) as u64).div_ceil(2));
            assert_eq!(stats.states, 14 + 7 * stats.blocks);
            assert_eq!(stats.core_cut_probes, 24);
            assert_eq!(stats.transitions, 21 + 22 * stats.blocks);
            assert_eq!(stats.cardinality_reads, stats.states - 1);
            assert_eq!(
                stats.setup_cardinality_reads,
                (2 + (n - 4) + (n - 4) / 2) as u64
            );
        }
    }

    #[test]
    fn all_core_predicates_and_bridge_connectors_are_preserved() {
        let multi_crossing = product(
            &["16", "16", "16", "2"],
            vec![
                ([0, 1], "1/256"),
                ([0, 2], "1/4"),
                ([1, 2], "1/4"),
                ([0, 3], "1"),
            ],
            None,
        );
        let (cost, _) = certified(&multi_crossing);
        assert_eq!(cost, &multi_crossing.scale * 4u32);
        assert_eq!(cost, unrestricted(&multi_crossing));

        let two_cycles = product(
            &["3", "5", "2", "1/3", "4", "1", "29", "11"],
            vec![
                ([0, 3], "1/7"),
                ([3, 7], "1/13"),
                ([7, 0], "1/19"),
                ([1, 4], "1/11"),
                ([4, 6], "1/17"),
                ([6, 1], "1/23"),
                ([7, 5], "1"),
                ([5, 4], "1"),
                ([6, 2], "1/2"),
            ],
            None,
        );
        let forest = Forest::peel(&two_cycles.graph);
        assert_eq!(forest.core, two_cycles.graph.full ^ bit(2));
        assert_eq!(forest.children[6], bit(2));
        assert_eq!(certified(&two_cycles).0, unrestricted(&two_cycles));
    }

    #[test]
    fn distinct_anchors_straddle_a_bushy_core_cut() {
        let case = product(
            &["2", "4", "16", "1", "256", "256", "256"],
            vec![
                ([0, 1], "2"),
                ([1, 2], "1"),
                ([2, 0], "1/8"),
                ([1, 3], "1"),
                ([2, 3], "2"),
                ([0, 4], "1/512"),
                ([0, 5], "1/128"),
                ([3, 6], "1/1024"),
            ],
            None,
        );
        let (cost, _) = certified(&case);
        assert_eq!(cost, &case.scale * 89u32 / 4u32);
        assert_eq!(cost, unrestricted(&case));
    }

    #[test]
    fn threshold_is_inclusive_but_does_not_certify_cheap_preassembly() {
        let mut edges = vec![
            ([0, 1], "1"),
            ([1, 2], "1"),
            ([2, 0], "1"),
            ([0, 3], "1/3"),
            ([3, 4], "1"),
        ];
        let equality = product(&["1", "1", "1", "3", "1"], edges.clone(), None);
        let (cost, _) = certified(&equality);
        assert_eq!(cost, BigUint::from(4u32) * &equality.scale);
        assert_eq!(cost, unrestricted(&equality));

        edges[3].1 = "1";
        let preassembly = product(&["2", "2", "2", "1", "1"], edges, None);
        assert_eq!(unrestricted(&preassembly), BigUint::from(15u32));
        let (outcome, stats) = run(&preassembly);
        let Outcome::Feasible { cost, plan } = outcome else {
            panic!("expected a feasible plan after missing the certificate");
        };
        assert_eq!(cost, BigUint::from(16u32));
        assert_eq!(
            validate_plan(&preassembly, &plan).unwrap().scaled_cost,
            cost
        );
        assert!(stats.states > 0 && stats.setup_cardinality_reads > 0);
        assert_eq!(stats.states, stats.cardinality_reads + 1);
    }

    #[test]
    fn partitioned_preassembly_beats_greedy_and_singleton_appends() {
        let case = product(
            &["8", "4", "4", "32", "1"],
            vec![
                ([0, 1], "1/8"),
                ([1, 2], "1/8"),
                ([2, 0], "1/8"),
                ([0, 3], "7/32"),
                ([3, 4], "1/32"),
            ],
            None,
        );
        // Joining {3,4} to {0} greedily costs 7/4. Delaying that operand until
        // the root instead pays 1 + 2 + 1/4 for the children and 7/128 at the root.
        let cost = partitioned_cost(&case);
        assert_eq!(cost, &case.scale * 423u32 / 128u32);
        assert_eq!(cost, unrestricted(&case));
    }

    #[test]
    fn partitioned_branching_wings_across_core_cuts_match_dpccp() {
        const FACTORS: [&str; 6] = ["1/7", "1/2", "1", "1", "3/2", "5"];
        let mut draw = seeded_draw(0x2359a61);
        let mut factor = || FACTORS[draw(FACTORS.len())];
        for sample in 0..24 {
            let bases = std::array::from_fn::<_, 9, _>(|_| factor());
            let edges = [
                [0, 4],
                [4, 7],
                [7, 0],
                [0, 5],
                [5, 1],
                [5, 6],
                [4, 2],
                [2, 3],
                [7, 8],
            ]
            .into_iter()
            .map(|edge| (edge, factor()))
            .collect();
            let case = product(&bases, edges, None);
            assert_eq!(
                partitioned_cost(&case),
                unrestricted(&case),
                "sample={sample}"
            );
        }
    }

    #[test]
    fn partitioned_wing_uses_the_highest_native_bit() {
        let n = Mask::BITS as usize;
        let mut edges = vec![([0, 1], "1"), ([1, 2], "1"), ([2, 0], "1")];
        edges.extend((3..n - 2).map(|v| ([0, v], "1")));
        edges.extend([([1, n - 2], "1"), ([n - 2, n - 1], "1")]);
        let case = product(&vec!["1"; n], edges, None);
        assert_eq!(partitioned_cost(&case), &case.scale * (n - 1));
    }

    fn partitioned_cost(case: &PreparedCase<FactorizedOracle>) -> BigUint {
        let mut deadline = SearchDeadline::new(Instant::now(), None);
        let (outcome, stats) = super::solve(case, &mut deadline).unwrap();
        let Outcome::Certified { cost, plan } = outcome else {
            panic!("expected a unified cyclic-wing certificate: {stats:?}");
        };
        assert_eq!(validate_plan(case, &plan).unwrap().scaled_cost, cost);
        cost
    }

    #[test]
    fn exact_ranks_distinguish_multipliers_that_round_to_one() {
        let case = product(
            &["1", "1", "1", "1", "1"],
            vec![
                ([0, 1], "1"),
                ([1, 2], "1"),
                ([2, 0], "1"),
                ([0, 3], "1000000000000000001/1000000000000000000"),
                ([0, 4], "999999999999999999/1000000000000000000"),
            ],
            None,
        );
        assert_eq!(certified(&case).0, unrestricted(&case));
    }

    #[test]
    fn deeper_wings_still_require_positive_floor_free_products() {
        let edges = vec![
            ([0, 1], "1"),
            ([1, 2], "1"),
            ([2, 0], "1/3"),
            ([1, 3], "1/3"),
            ([3, 4], "1"),
        ];
        let bases = ["1", "1", "1", "3", "1"];
        let floored = product(&bases, edges.clone(), Some("1"));
        let (outcome, stats) = run(&floored);
        assert!(matches!(outcome, Outcome::Skipped));
        assert_eq!(stats.setup_cardinality_reads, 0);

        let zero_floor = product(&bases, edges.clone(), Some("0"));
        assert_eq!(certified(&zero_floor).0, unrestricted(&zero_floor));
        let mut zero_edges = edges;
        zero_edges[2].1 = "0";
        let zero_factor = product(&bases, zero_edges, None);
        let (outcome, stats) = run(&zero_factor);
        assert!(matches!(outcome, Outcome::Skipped));
        assert_eq!((stats.setup_cardinality_reads, stats.states), (1, 0));

        for case in [&floored, &zero_factor] {
            let mut deadline = SearchDeadline::new(Instant::now(), None);
            let (outcome, _) = super::solve(case, &mut deadline).unwrap();
            assert!(matches!(outcome, Outcome::Skipped));
        }
        assert_eq!(partitioned_cost(&zero_floor), unrestricted(&zero_floor));
    }

    #[test]
    fn elapsed_deadline_stops_before_reading_cards() {
        let case = product(
            &["1"; 4],
            vec![([0, 1], "1"), ([1, 2], "1"), ([2, 0], "1"), ([1, 3], "1")],
            Some("1"),
        );
        let mut deadline = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
        let (outcome, stats) = super::solve(&case, &mut deadline).unwrap();
        assert!(matches!(outcome, Outcome::TimedOut));
        assert_eq!(stats.setup_cardinality_reads, 0);
    }

    #[test]
    fn refuses_oversized_core_scans_and_prefix_domains_before_search() {
        let mut cycle: Vec<_> = (0..24).map(|v| ([v, (v + 1) % 24], "1")).collect();
        cycle.push(([0, 24], "1"));
        let large_core = product(&["1"; 25], cycle, None);
        let (outcome, stats) = run(&large_core);
        assert!(matches!(outcome, Outcome::Skipped));
        assert_eq!(
            (stats.setup_cardinality_reads, stats.core_cut_probes),
            (0, 0)
        );

        // 16^4 root prefix states fill the state budget even before proper subsets.
        let mut window = vec![([0, 1], "1"), ([1, 2], "1"), ([2, 3], "1"), ([3, 0], "1")];
        window.extend((4..64).map(|v| ([v % 4, v], "1")));
        let large_prefix = product(&["1"; 64], window, None);
        let (outcome, stats) = run(&large_prefix);
        assert!(matches!(outcome, Outcome::Skipped));
        assert_eq!(stats.blocks, 60);
        assert_eq!(
            (stats.cardinality_reads, stats.states, stats.transitions),
            (0, 0, 0)
        );

        // 12,799 prefix states but over 500,000 relaxations.
        let mut clique: Vec<_> = (0..11)
            .flat_map(|u| ((u + 1)..11).map(move |v| ([u, v], "1")))
            .collect();
        clique.extend((11..17).map(|v| ([v % 2, v], "1")));
        let large_transitions = product(&["1"; 17], clique, None);
        let (outcome, stats) = run(&large_transitions);
        assert!(matches!(outcome, Outcome::Skipped));
        assert!(stats.core_cut_probes > 0);
        assert_eq!(
            (stats.cardinality_reads, stats.states, stats.transitions),
            (0, 0, 0)
        );
    }

    #[test]
    fn floored_leaf_pairs_tie_but_raw_multipliers_must_not() {
        let case = product(
            &["1/5", "10", "10", "6", "1"],
            vec![
                ([0, 1], "9/40"),
                ([1, 2], "1"),
                ([2, 0], "9/40"),
                ([3, 0], "1/2"), // Raw leaf multiplier 3.
                ([0, 4], "2"),   // Raw leaf multiplier 2.
            ],
            Some("1"),
        );
        assert_eq!(case.card(bit(0) | bit(3)).unwrap(), case.scale);
        assert_eq!(case.card(bit(0) | bit(4)).unwrap(), case.scale);
        let (cost, stats) = certified(&case);
        assert_eq!(cost, &case.scale * 101u32 / 10u32);
        assert_eq!(cost, unrestricted(&case));
        assert_eq!((stats.setup_cardinality_reads, stats.blocks), (1, 2));
    }

    #[test]
    fn direct_leaves_allow_zero_bases_and_edges_with_or_without_floor() {
        let edges = [
            ([0, 1], "1"),
            ([1, 2], "1/2"),
            ([2, 0], "1"),
            ([1, 3], "3/2"),
            ([4, 1], "1/3"),
        ];
        // Force each zero source independently: core base/edge, leaf base/edge.
        for (zero_base, zero_edge) in [
            (Some(2), None),
            (Some(4), None),
            (None, Some(1)),
            (None, Some(4)),
        ] {
            let mut bases = ["2", "3", "4", "5", "6"];
            let mut edges = edges;
            if let Some(v) = zero_base {
                bases[v] = "0";
            }
            if let Some(e) = zero_edge {
                edges[e].1 = "0";
            }
            for (floor, minimum) in [(None, 0u32), (Some("0"), 0), (Some("1"), 4)] {
                let case = product(&bases, edges.to_vec(), floor);
                let (cost, _) = certified(&case);
                assert_eq!(cost, &case.scale * minimum);
                assert_eq!(cost, unrestricted(&case));
            }
        }
    }

    #[test]
    fn auto_certifies_direct_leaves_with_an_active_floor_at_both_dispatch_sizes() {
        let opts = crate::parse_options(["--input", "-"].map(str::to_owned).into_iter()).unwrap();
        for n in [7, 22] {
            let mut edges = vec![([0, 1], "1"), ([1, 2], "1"), ([2, 0], "1")];
            edges.extend((3..n).map(|v| ([0, v], "1/2")));
            let mut bases = vec!["3"; n];
            bases[3] = "0";
            let case = product(&bases, edges, Some("1"));
            let result = super::super::execute::run_one_inner(&case, &opts)
                .unwrap()
                .pop()
                .unwrap();
            assert_eq!(result["dispatch_engine"], "cyclic-wings");
            assert_eq!(result["plan_valid"], true);
            assert_eq!(result["value"], (n - 1).to_string());
        }
    }

    #[test]
    fn random_cycles_with_direct_leaves_match_dpccp_at_both_floors() {
        const FACTORS: [&str; 7] = ["1/8", "1/3", "1/2", "1", "4/3", "2", "5"];
        let mut draw = seeded_draw(0x876b_18b4_df41_47c3);
        for sample in 0..96 {
            let core = 3 + draw(4);
            let n = core + 2 + draw(3);
            let mut bases: Vec<_> = (0..n).map(|_| FACTORS[draw(FACTORS.len())]).collect();
            let mut edges: Vec<_> = (0..core)
                .map(|v| ([v, (v + 1) % core], FACTORS[draw(FACTORS.len())]))
                .collect();
            for u in 0..core {
                for v in (u + 2)..core {
                    if (u != 0 || v != core - 1) && draw(2) == 0 {
                        edges.push(([u, v], FACTORS[draw(FACTORS.len())]));
                    }
                }
            }
            let anchor = draw(core);
            for leaf in core..n {
                let parent = if sample % 2 == 0 { anchor } else { draw(core) };
                edges.push(([leaf, parent], FACTORS[draw(FACTORS.len())]));
            }
            match sample % 4 {
                2 => bases[draw(n)] = "0",
                3 => {
                    let idx = draw(edges.len());
                    edges[idx].1 = "0";
                }
                _ => {}
            }
            for floor in [Some("0"), Some("1")] {
                let case = product(&bases, edges.clone(), floor);
                let (cost, stats) = certified(&case);
                assert_eq!(cost, unrestricted(&case), "sample={sample} floor={floor:?}");
                assert_eq!(stats.blocks, (n - core) as u64);
                assert_eq!(stats.states, stats.cardinality_reads + 1);
            }
        }
    }

    #[test]
    fn certified_random_rational_products_match_unrestricted_dp() {
        const CORE_FACTORS: [&str; 6] = ["1/7", "1/3", "1/2", "1", "4/3", "3/2"];
        // The wing multipliers are the same in both regimes; internal edge cards differ.
        const EXPENSIVE_WINGS: [&str; 5] = [
            "1/9009009",
            "1/3003003",
            "2/3003003",
            "3/6006006",
            "5/9009009",
        ];
        const CHEAP_WINGS: [&str; 5] = ["1/3", "1", "2", "3/2", "5/3"];
        let mut draw = seeded_draw(0x1042a10c58db);
        for sample in 0..72 {
            let k = 3 + draw(3);
            let n = k + 1 + draw(4);
            let mut bases = (0..k)
                .map(|_| CORE_FACTORS[draw(CORE_FACTORS.len())])
                .collect::<Vec<_>>();
            let mut edges = (0..k)
                .map(|v| ([v, (v + 1) % k], CORE_FACTORS[draw(CORE_FACTORS.len())]))
                .collect::<Vec<_>>();
            for u in 0..k {
                for v in (u + 2)..k {
                    if (u != 0 || v != k - 1) && draw(2) == 0 {
                        edges.push(([u, v], CORE_FACTORS[draw(CORE_FACTORS.len())]));
                    }
                }
            }
            let expensive = sample % 3 != 0;
            let (wing_base, wing_factors) = if expensive {
                ("3003003", EXPENSIVE_WINGS)
            } else {
                ("1", CHEAP_WINGS)
            };
            for v in k..n {
                bases.push(wing_base);
                edges.push(([draw(v), v], wing_factors[draw(wing_factors.len())]));
            }
            // Shuffle core and wing labels together, preserving their factors.
            let mut labels: Vec<_> = (0..n).collect();
            for i in (1..n).rev() {
                labels.swap(i, draw(i + 1));
            }
            let mut relabeled = vec![""; n];
            for (old, &new) in labels.iter().enumerate() {
                relabeled[new] = bases[old];
            }
            for ([u, v], _) in &mut edges {
                *u = labels[*u];
                *v = labels[*v];
            }
            let case = product(&relabeled, edges, None);
            let (outcome, stats) = run(&case);
            match outcome {
                Outcome::Certified { cost, plan } => {
                    assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
                    assert_eq!(cost, unrestricted(&case), "sample={sample}");
                    assert_eq!(stats.states, stats.cardinality_reads + 1);
                }
                Outcome::Feasible { cost, plan } => {
                    assert!(!expensive, "expected certification for sample {sample}");
                    assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
                    let opt = unrestricted(&case);
                    assert!(cost >= opt, "sample={sample}");
                    let result = super::super::support_bnb::run_support_bnb_with_seed(
                        &case,
                        crate::bnb_config::EXACT_AUTO_CYCLIC_BNB,
                        None,
                        true,
                        Some((cost, plan)),
                    )
                    .unwrap();
                    assert_eq!(result["value"], case.original_value(&opt).to_string_exact());
                    // Unified solve also certifies these small positive core cases directly.
                    assert_eq!(partitioned_cost(&case), opt);
                }
                Outcome::Skipped => panic!("small positive case was skipped: {stats:?}"),
                Outcome::TimedOut => panic!("no deadline was configured"),
            }
        }
    }

    fn seeded_draw(mut state: u64) -> impl FnMut(usize) -> usize {
        move |bound| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % bound as u64) as usize
        }
    }

    fn product(
        bases: &[&str],
        edges: Vec<([usize; 2], &str)>,
        floor: Option<&str>,
    ) -> PreparedCase<FactorizedOracle> {
        let (edges, factors): (Vec<_>, Vec<_>) = edges.into_iter().unzip();
        let input = InputCase {
            name: "exact-wing-test".into(),
            n: bases.len(),
            m: edges.len(),
            edges,
            base_cards: Some(bases.iter().map(|v| (*v).to_owned()).collect()),
            edge_selectivities: Some(factors.into_iter().map(str::to_owned).collect()),
            card_floor: floor.map(str::to_owned),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected a factorized fixture");
        };
        case
    }

    fn run(case: &PreparedCase<FactorizedOracle>) -> (Outcome, Stats) {
        super::solve_single_prefix(case, &mut SearchDeadline::new(Instant::now(), None)).unwrap()
    }

    fn certified(case: &PreparedCase<FactorizedOracle>) -> (BigUint, Stats) {
        let (outcome, stats) = run(case);
        let Outcome::Certified { cost, plan } = outcome else {
            panic!("not certified: {stats:?}")
        };
        assert_eq!(validate_plan(case, &plan).unwrap().scaled_cost, cost);
        (cost, stats)
    }

    fn unrestricted(case: &PreparedCase<FactorizedOracle>) -> BigUint {
        let result = run_dpccp(case, None, false, false, false).unwrap();
        assert_eq!(result["status"], "optimal");
        assert_eq!(result["plan_valid"], true);
        let value = Rational::parse(result["value"].as_str().unwrap()).unwrap();
        value.numerator * (&case.scale / value.denominator)
    }
}

//! Strict-cap tree AND/OR completion using projected lower bounds on physical supports.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::mem::size_of;
use std::num::NonZeroU32;

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

use super::bushy_ikkbz::ikkbz_order_from_cherry_in;
use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::model::{JoinTree, Mask, PreparedCase, Rational, SearchDeadline};
use super::strong_bounds::ShapeCharts;

pub(crate) const FRACTION_BITS: usize = 40;
const MAX_STATES: usize = 80_000;
const MAX_MEMO_BYTES: usize = 16 * 1024 * 1024;
const MAX_CUTS: usize = 2_000_000;
const MAX_EXACT_CARDS: usize = 32_000;
const MAX_SCHEDULE_WORK: usize = 400_000;
const MAX_FACTOR_BITS: u64 = 65_536;
const BLOCK_WIDTH: usize = 8;
const BLOCK_SIZE: usize = 1 << BLOCK_WIDTH;
const MAX_VERTICES: usize = Mask::BITS as usize;

#[derive(Default)]
pub(crate) struct Outcome {
    pub(crate) complete: bool,
    pub(crate) best: Option<(BigUint, JoinTree)>,
    pub(crate) stats: Stats,
}

#[derive(Default, serde::Serialize)]
pub(crate) struct Stats {
    pub(crate) supports: usize,
    pub(crate) expanded: usize,
    pub(crate) cuts: usize,
    pub(crate) exact_cards: usize,
    // Constructor reads, already included in exact_cards.
    pub(crate) edge_cards: usize,
    pub(crate) exact_memo: usize,
    pub(crate) filtered_cuts: usize,
    pub(crate) seeded_schedules: usize,
    pub(crate) inventories: usize,
}

#[cfg(test)]
pub(crate) fn replay<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    cap: &BigUint,
    deadline: &SearchDeadline,
) -> Result<Outcome, String> {
    replay_with(case, support, cap, deadline, |_| 0, None)
}

/// `proper` is an unconditional lower bound on the non-root charges, in
/// units of 2^-FRACTION_BITS. Use zero for a missing projection.
/// With inventories, completeness covers exactly the union of those families.
pub(crate) fn replay_with<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    cap: &BigUint,
    deadline: &SearchDeadline,
    proper: impl FnMut(Mask) -> u128,
    inventories: Option<&[Vec<Mask>]>,
) -> Result<Outcome, String> {
    replay_filtered(case, support, cap, deadline, proper, inventories, |_| true)
}

/// `eligible` is a necessary condition on nonsingleton operands of every plan
/// strictly below the initial cap in the declared union of inventories (or
/// the unrestricted family for `None`). Its answer must be stable for a mask.
/// Bounds proved after this filter are private to the replay and its cap.
/// A matching-specific `proper` may be used when replaying only that matching.
pub(crate) fn replay_filtered<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    cap: &BigUint,
    deadline: &SearchDeadline,
    proper: impl FnMut(Mask) -> u128,
    inventories: Option<&[Vec<Mask>]>,
    eligible: impl FnMut(Mask) -> bool,
) -> Result<Outcome, String> {
    let Some(tree) = case.factorized_tree() else {
        return Ok(Outcome::default());
    };
    if support == 0 || !case.graph.connected(support) {
        return Err("physical replay requires a connected support".into());
    }
    if cap.is_zero() {
        return Ok(Outcome {
            complete: true,
            ..Outcome::default()
        });
    }
    let grid = Grid { scale: &case.scale };
    if deadline.reached_now()
        || cap.bits() > MAX_FACTOR_BITS
        || case.scale.bits() > MAX_FACTOR_BITS
        || grid.up(cap) == u128::MAX
        || !fits_factors(tree, case.graph.full)
    {
        return Ok(Outcome::default());
    }
    let plain = ShapeCharts::new(tree).proper_scaled_in(support, &case.scale);
    let plain = plain.iter().map(|value| grid.down(value)).collect();
    let mut stats = Stats::default();
    let geometry = Geometry::new(tree, support, &grid, |mask| {
        read_card(case, deadline, &mut stats.exact_cards, mask)
    });
    stats.edge_cards = stats.exact_cards;
    let geometry = match geometry {
        Ok(value) => value,
        Err(Stop::Limit) => {
            return Ok(Outcome {
                stats,
                ..Outcome::default()
            })
        }
        Err(Stop::Input(error)) => return Err(error),
    };
    // Include the old and new allocations during table growth, plus two
    // separately allocated (and transiently cloned) exact integers per memo.
    let row_bytes = 4 * (size_of::<(Mask, Node)>() + 1);
    let memo_bytes = 4 * size_of::<Memo>() + 64 + 4 * cap.bits().div_ceil(8) as usize;
    let search = Search {
        case,
        tree,
        deadline,
        root: support,
        grid,
        geometry,
        proper,
        eligible,
        plain,
        nodes: HashMap::new(),
        memos: Vec::new(),
        row_bytes,
        memo_bytes,
        memory_used: 0,
        scope: None,
        generation: 0,
        root_best: None,
        stats,
        schedule_work: 0,
    };
    search.run(cap, inventories)
}

#[derive(Clone, Copy)]
struct SeedScope {
    vertices: Mask,
    cut_vertices: Mask,
}

struct Search<'a, O, F, E> {
    case: &'a PreparedCase<O>,
    tree: &'a FactorizedTreeData,
    deadline: &'a SearchDeadline,
    root: Mask,
    grid: Grid<'a>,
    geometry: Geometry,
    proper: F,
    eligible: E,
    plain: Vec<u128>,
    nodes: HashMap<Mask, Node>,
    memos: Vec<Memo>,
    row_bytes: usize,
    memo_bytes: usize,
    memory_used: usize,
    scope: Option<SeedScope>,
    generation: usize,
    root_best: Option<(BigUint, Witness)>,
    stats: Stats,
    schedule_work: usize,
}

struct Node {
    base: u128,
    memo: Option<NonZeroU32>,
    top: u8,
    positive: bool,
    eligible: Option<bool>,
}

// Most masks only occur in arc peeks. Keep exact values and scope-specific
// proof state out of their hot projection rows.
struct Memo {
    generation: usize,
    card: Option<BigUint>,
    bound: Option<Bound>,
}

struct Bound {
    down: u128,
    exact: BigUint,
    witness: Option<Witness>,
}

#[derive(Clone, Copy)]
enum Witness {
    Cut(Mask),
    Linear(Mask),
}

struct Arc {
    grid_lower: u128,
    small: Mask,
    large: Mask,
}

enum Stop {
    Limit,
    Input(String),
}

fn read_card<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    deadline: &SearchDeadline,
    reads: &mut usize,
    mask: Mask,
) -> Result<BigUint, Stop> {
    if *reads == MAX_EXACT_CARDS || (*reads & 63 == 0 && deadline.reached_now()) {
        return Err(Stop::Limit);
    }
    *reads += 1;
    Ok(case.card(mask).map_err(Stop::Input)?.borrow().clone())
}

impl<O: CardinalityOracle, F: FnMut(Mask) -> u128, E: FnMut(Mask) -> bool> Search<'_, O, F, E> {
    fn run(mut self, cap: &BigUint, inventories: Option<&[Vec<Mask>]>) -> Result<Outcome, String> {
        let mut outcome = Outcome {
            complete: true,
            ..Outcome::default()
        };
        let unrestricted = std::iter::once(None);
        let inventories =
            inventories.map(|family| family.iter().map(|seeds| Some(seeds.as_slice())));
        let trials = unrestricted
            .take(inventories.is_none() as usize)
            .chain(inventories.into_iter().flatten());
        for seeds in trials {
            if self.deadline.reached_now() || self.stats.inventories == MAX_STATES {
                outcome.complete = false;
                break;
            }
            self.scope = seeds.map(|seeds| self.seed_scope(seeds)).transpose()?;
            self.generation += 1;
            self.stats.inventories += 1;
            if self.root.count_ones() == 1 {
                outcome.best = Some((BigUint::ZERO, leaf(self.root)));
                break;
            }
            if self.scope.is_some_and(|scope| scope.vertices == 0) {
                continue;
            }
            let strict = outcome.best.as_ref().map_or(cap, |(cost, _)| cost);
            let result = self.visit(self.root, strict);
            if let Some((cost, witness)) = self.root_best.take() {
                outcome.best = Some((cost, self.reify(self.root, witness)));
            }
            match result {
                Err(Stop::Input(error)) => return Err(error),
                Err(Stop::Limit) => {
                    outcome.complete = false;
                    break;
                }
                Ok(_) => {}
            }
        }
        self.stats.supports = self.nodes.len();
        self.stats.exact_memo = self.memos.len();
        outcome.stats = self.stats;
        Ok(outcome)
    }

    fn seed_scope(&self, seeds: &[Mask]) -> Result<SeedScope, String> {
        let mut vertices = 0;
        let mut cut_vertices = 0;
        for &seed in seeds {
            if seed.count_ones() != 2
                || seed & !self.root != 0
                || seed & vertices != 0
                || !self.case.graph.connected(seed)
            {
                return Err("physical replay seeds must be disjoint support edges".into());
            }
            vertices |= seed;
            cut_vertices |= seed ^ bit(self.geometry.top(seed));
        }
        Ok(SeedScope {
            vertices,
            cut_vertices,
        })
    }

    // A positive return is the exact minimum within this inventory. A miss
    // excludes only costs strictly below the requested cap.
    fn visit(&mut self, mask: Mask, cap: &BigUint) -> Result<Option<BigUint>, Stop> {
        if cap.is_zero() {
            return Ok(None);
        }
        if mask.count_ones() == 1 {
            return Ok(Some(BigUint::ZERO));
        }
        let lower = self.look_up(mask)?;
        if let Some(bound) = self.bound(mask) {
            if &bound.exact >= cap {
                return Ok(None);
            }
            if bound.witness.is_some() {
                return Ok(Some(bound.exact.clone()));
            }
        }
        if lower >= self.grid.up(cap) {
            return Ok(None);
        }
        self.stats.expanded += 1;
        let card = self.open_exact(mask, cap)?;
        if &card >= cap {
            self.save(mask, cap.clone(), None);
            return Ok(None);
        }
        if mask.count_ones() == 2 {
            let witness = Witness::Cut(mask & (mask - 1));
            self.record_root(mask, &card, witness);
            self.save(mask, card.clone(), Some(witness));
            return Ok(Some(card));
        }
        if let Some(scope) = self.scope {
            let seed = mask & scope.vertices;
            if seed.count_ones() == 2
                && self.nodes[&mask].positive
                && mask & !self.tree.floor_free_mask == 0
            {
                return self.finish_linear(mask, seed, cap, card);
            }
        }
        self.split(mask, cap - &card, card)
    }

    fn split(
        &mut self,
        mask: Mask,
        mut residual: BigUint,
        card: BigUint,
    ) -> Result<Option<BigUint>, Stop> {
        let mut grid_cap = self.grid.up(&residual);
        let mut arcs = self.choices(mask, grid_cap)?;
        arcs.sort_unstable_by_key(|arc| (arc.grid_lower, arc.small.count_ones(), arc.small));
        let mut witness = None;
        for Arc {
            grid_lower,
            small,
            large,
        } in arcs
        {
            if grid_lower >= grid_cap {
                break;
            }
            if self.lower(small).saturating_add(self.lower(large)) >= grid_cap {
                continue;
            }
            let large_lower = self.scaled_lower(large);
            if large_lower >= residual {
                continue;
            }
            let small_cap = &residual - &large_lower;
            let Some(left) = self.visit(small, &small_cap)? else {
                continue;
            };
            let Some(right) = self.visit(large, &(&residual - &left))? else {
                continue;
            };
            residual = left + right;
            grid_cap = self.grid.up(&residual);
            let found = Witness::Cut(small);
            self.record_root(mask, &(&card + &residual), found);
            witness = Some(found);
        }
        let bound = card + residual;
        self.save(mask, bound.clone(), witness);
        Ok(witness.map(|_| bound))
    }

    fn choices(&mut self, mask: Mask, grid_cap: u128) -> Result<Vec<Arc>, Stop> {
        let top = self.nodes[&mask].top as usize;
        let seed_cuts = self.scope.map_or(0, |scope| scope.cut_vertices);
        let mut cuts = mask & !(bit(top) | seed_cuts);
        let mut arcs = Vec::new();
        while cuts != 0 {
            let v = take_vertex(&mut cuts);
            if self.stats.cuts == MAX_CUTS
                || (self.stats.cuts & 127 == 0 && self.deadline.reached_now())
            {
                return Err(Stop::Limit);
            }
            self.stats.cuts += 1;
            let mut small = mask & self.geometry.descendants[v];
            let mut large = mask ^ small;
            if small.count_ones() > large.count_ones() {
                std::mem::swap(&mut small, &mut large);
            }
            if let Some(scope) = self.scope {
                // Prescribed seed edges never cross this cut. Thus an operand
                // meets a seed vertex iff it contains that whole seed.
                if (small.count_ones() > 1 && small & scope.vertices == 0)
                    || (large.count_ones() > 1 && large & scope.vertices == 0)
                {
                    continue;
                }
            }
            let left = self.look_up(small)?;
            if left >= grid_cap {
                continue;
            }
            let grid_lower = left.saturating_add(self.look_up(large)?);
            if grid_lower < grid_cap {
                if !self.operand_allowed(small) || !self.operand_allowed(large) {
                    self.stats.filtered_cuts += 1;
                    continue;
                }
                arcs.push(Arc {
                    grid_lower,
                    small,
                    large,
                });
            }
        }
        Ok(arcs)
    }

    fn operand_allowed(&mut self, mask: Mask) -> bool {
        if mask.count_ones() == 1 {
            return true;
        }
        let predicate = &mut self.eligible;
        let operand = self
            .nodes
            .get_mut(&mask)
            .expect("viable operand is indexed");
        *operand.eligible.get_or_insert_with(|| predicate(mask))
    }

    fn finish_linear(
        &mut self,
        support: Mask,
        seed: Mask,
        cap: &BigUint,
        mut total: BigUint,
    ) -> Result<Option<BigUint>, Stop> {
        self.schedule_work += (support.count_ones() as usize).pow(2);
        if self.schedule_work > MAX_SCHEDULE_WORK || self.deadline.reached_now() {
            return Err(Stop::Limit);
        }
        self.stats.seeded_schedules += 1;
        // The exact one-seed optimum can replace a strict plan's operand:
        // it preserves the matching and cannot raise the total. The outside
        // filter only excludes whole-plan-ineligible operands.
        let order = ikkbz_order_from_cherry_in(&self.tree.adj_q, support, seed, None);
        let mut mask = seed;
        self.look_up(seed)?;
        let mut charge = self.open_exact(seed, cap)?;
        for v in order {
            total += &charge;
            if &total >= cap {
                self.save(support, cap.clone(), None);
                return Ok(None);
            }
            let adjacent = self.case.graph.adjacency[v] & mask;
            debug_assert_eq!(adjacent.count_ones(), 1);
            mask |= bit(v);
            if mask == support {
                break;
            }
            // The unclamped exact scaled product changes by just the append factor.
            let parent = adjacent.trailing_zeros() as usize;
            let (_, q) = self.tree.adj_q[parent]
                .iter()
                .find(|(u, _)| *u == v)
                .expect("an append has exactly one tree edge to its prefix");
            charge *= &q.numerator;
            charge /= &q.denominator;
        }
        debug_assert_eq!(mask, support);
        let witness = Witness::Linear(seed);
        self.record_root(support, &total, witness);
        self.save(support, total.clone(), Some(witness));
        Ok(Some(total))
    }

    fn look_up(&mut self, mask: Mask) -> Result<u128, Stop> {
        if mask.count_ones() == 1 {
            return Ok(0);
        }
        if let Some(node) = self.nodes.get(&mask) {
            return Ok(self.node_lower(node));
        }
        if self.nodes.len() == MAX_STATES {
            return Err(Stop::Limit);
        }
        self.charge_memory(self.row_bytes)?;
        let size = mask.count_ones() as usize;
        let top = self.geometry.top(mask);
        let (charge, positive, edge_proper) = self.geometry.bounds(mask, top, size > 2);
        let proper = if size == 2 {
            0
        } else {
            (self.proper)(mask).max(self.plain[size]).max(edge_proper)
        };
        let base = charge.saturating_add(proper);
        self.nodes.insert(
            mask,
            Node {
                base,
                top: top as u8,
                positive,
                eligible: None,
                memo: None,
            },
        );
        Ok(base)
    }

    fn lower(&self, mask: Mask) -> u128 {
        if mask.count_ones() == 1 {
            0
        } else {
            self.node_lower(&self.nodes[&mask])
        }
    }

    fn scaled_lower(&self, mask: Mask) -> BigUint {
        if mask.count_ones() == 1 {
            return BigUint::ZERO;
        }
        let node = &self.nodes[&mask];
        match self.node_bound(node) {
            Some(bound) if bound.down >= node.base => bound.exact.clone(),
            _ => self.grid.to_scaled(node.base),
        }
    }

    fn bound(&self, mask: Mask) -> Option<&Bound> {
        self.node_bound(&self.nodes[&mask])
    }

    fn card(&mut self, mask: Mask) -> Result<BigUint, Stop> {
        read_card(self.case, self.deadline, &mut self.stats.exact_cards, mask)
    }

    fn node_bound(&self, node: &Node) -> Option<&Bound> {
        let memo = &self.memos[node.memo?.get() as usize - 1];
        if memo.generation == self.generation {
            memo.bound.as_ref()
        } else {
            None
        }
    }

    fn node_lower(&self, node: &Node) -> u128 {
        self.node_bound(node)
            .map_or(node.base, |bound| node.base.max(bound.down))
    }

    fn open_exact(&mut self, mask: Mask, cap: &BigUint) -> Result<BigUint, Stop> {
        let id = self.memo_id(mask)?;
        if let Some(card) = &self.memos[id].card {
            return Ok(card.clone());
        }
        let card = self.card(mask)?;
        if &card < cap {
            self.memos[id].card = Some(card.clone());
        }
        Ok(card)
    }

    fn memo_id(&mut self, mask: Mask) -> Result<usize, Stop> {
        if let Some(id) = self.nodes[&mask].memo {
            return Ok(id.get() as usize - 1);
        }
        self.charge_memory(self.memo_bytes)?;
        let id = self.memos.len();
        self.memos.push(Memo {
            generation: self.generation,
            card: None,
            bound: None,
        });
        self.nodes
            .get_mut(&mask)
            .expect("expanded support is indexed")
            .memo = NonZeroU32::new(id as u32 + 1);
        Ok(id)
    }

    fn charge_memory(&mut self, bytes: usize) -> Result<(), Stop> {
        self.memory_used += bytes;
        if self.memory_used > MAX_MEMO_BYTES {
            Err(Stop::Limit)
        } else {
            Ok(())
        }
    }

    fn save(&mut self, mask: Mask, exact: BigUint, witness: Option<Witness>) {
        let id = self.nodes[&mask]
            .memo
            .expect("expanded support has exact memo");
        let memo = &mut self.memos[id.get() as usize - 1];
        let down = self.grid.down(&exact);
        memo.generation = self.generation;
        memo.bound = Some(Bound {
            down,
            exact,
            witness,
        });
    }

    fn record_root(&mut self, mask: Mask, cost: &BigUint, witness: Witness) {
        if mask == self.root {
            self.root_best = Some((cost.clone(), witness));
        }
    }

    fn reify(&self, mask: Mask, witness: Witness) -> JoinTree {
        match witness {
            Witness::Linear(seed) => {
                let v = seed & (seed - 1);
                let mut tree = join(leaf(seed ^ v), leaf(v));
                for v in ikkbz_order_from_cherry_in(&self.tree.adj_q, mask, seed, None) {
                    tree = join(tree, JoinTree::Leaf(v));
                }
                tree
            }
            Witness::Cut(small) => {
                let child = |s: Mask| {
                    if s.count_ones() == 1 {
                        leaf(s)
                    } else {
                        let witness = self
                            .bound(s)
                            .and_then(|bound| bound.witness)
                            .expect("certified operand");
                        self.reify(s, witness)
                    }
                };
                join(child(small), child(mask ^ small))
            }
        }
    }
}

pub(super) struct Grid<'a> {
    pub(super) scale: &'a BigUint,
}

impl Grid<'_> {
    pub(super) fn down(&self, scaled: &BigUint) -> u128 {
        ((scaled << FRACTION_BITS) / self.scale)
            .to_u128()
            .unwrap_or(u128::MAX)
    }

    pub(super) fn up(&self, scaled: &BigUint) -> u128 {
        if scaled.is_zero() {
            return 0;
        }
        ((((scaled << FRACTION_BITS) - 1u32) / self.scale) + 1u32)
            .to_u128()
            .unwrap_or(u128::MAX)
    }

    fn to_scaled(&self, lower: u128) -> BigUint {
        // Exact scaled costs are integers, so ceiling remains admissible.
        ((BigUint::from(lower) * self.scale) + ((1u64 << FRACTION_BITS) - 1)) >> FRACTION_BITS
    }
}

struct Geometry {
    descendants: [Mask; MAX_VERTICES],
    by_rank: Vec<usize>,
    bases: Vec<Down>,
    floor: u128,
    blocks: Vec<Block>,
}

struct Block {
    products: [Down; BLOCK_SIZE],
    top: [u8; BLOCK_SIZE],
    edges: [EdgeMoments; BLOCK_SIZE],
}

/// Subset summary over the vertex-indexed parent edges, excluding the support top.
#[derive(Clone, Copy)]
struct EdgeMoments {
    without_max: u128,
    max_lambda: u128,
    min_delta: u128,
    min_cherry: u128,
}

impl EdgeMoments {
    const EMPTY: Self = Self {
        without_max: 0,
        max_lambda: 0,
        min_delta: u128::MAX,
        min_cherry: u128::MAX,
    };

    fn single(lambda: u128, delta: u128, cherry: u128) -> Self {
        Self {
            without_max: 0,
            max_lambda: lambda,
            min_delta: delta,
            min_cherry: cherry,
        }
    }

    #[inline]
    fn merge(self, other: Self) -> Self {
        // The smaller block maximum survives. Never subtract from a saturated total.
        Self {
            without_max: self
                .without_max
                .saturating_add(other.without_max)
                .saturating_add(self.max_lambda.min(other.max_lambda)),
            max_lambda: self.max_lambda.max(other.max_lambda),
            min_delta: self.min_delta.min(other.min_delta),
            min_cherry: self.min_cherry.min(other.min_cherry),
        }
    }

    fn proper(self) -> u128 {
        self.min_cherry
            .max(self.without_max.saturating_add(self.min_delta))
    }
}

impl Geometry {
    fn new(
        tree: &FactorizedTreeData,
        support: Mask,
        grid: &Grid<'_>,
        mut card: impl FnMut(Mask) -> Result<BigUint, Stop>,
    ) -> Result<Self, Stop> {
        let mut by_rank = Vec::with_capacity(support.count_ones() as usize);
        let mut descendants = [0; MAX_VERTICES];
        let mut q = [Down::ONE; MAX_VERTICES];
        Self::orient(
            tree,
            support,
            support.trailing_zeros() as usize,
            MAX_VERTICES,
            &mut by_rank,
            &mut descendants,
            &mut q,
        );
        let mut ranks = [u8::MAX; MAX_VERTICES];
        for (rank, &v) in by_rank.iter().enumerate() {
            ranks[v] = rank as u8;
        }
        let mut edge = [EdgeMoments::EMPTY; MAX_VERTICES];
        for &v in &by_rank[1..] {
            let (parent, lambda) = tree.adj_lam[v]
                .iter()
                .find(|(u, _)| ranks[*u] < ranks[v])
                .expect("nonroot vertex has one parent edge");
            let value = card(bit(v) | bit(*parent))?;
            if &value < lambda {
                return Err(Stop::Input(
                    "tree edge lower bound exceeds its exact cardinality".into(),
                ));
            }
            let delta = &value - lambda;
            edge[v] = EdgeMoments::single(grid.down(lambda), grid.down(&delta), grid.down(&value));
        }
        let blocks = q
            .chunks_exact(BLOCK_WIDTH)
            .zip(ranks.chunks_exact(BLOCK_WIDTH))
            .zip(edge.chunks_exact(BLOCK_WIDTH))
            .take(tree.n.div_ceil(BLOCK_WIDTH))
            .map(|((q, ranks), edge)| {
                let mut products = [Down::ONE; BLOCK_SIZE];
                let mut top = [u8::MAX; BLOCK_SIZE];
                let mut edges = [EdgeMoments::EMPTY; BLOCK_SIZE];
                for mask in 1usize..BLOCK_SIZE {
                    let v = mask.trailing_zeros() as usize;
                    let remainder = mask & (mask - 1);
                    products[mask] = products[remainder].mul(q[v]);
                    top[mask] = top[remainder].min(ranks[v]);
                    edges[mask] = edges[remainder].merge(edge[v]);
                }
                Block {
                    products,
                    top,
                    edges,
                }
            })
            .collect();
        let bases = tree
            .raw_bases
            .iter()
            .enumerate()
            .map(|(v, base)| {
                if support & bit(v) == 0 {
                    Down::ONE
                } else {
                    Down::from_rational(base)
                }
            })
            .collect();
        let floor = tree
            .floor
            .as_ref()
            .map_or(0, |f| Down::from_rational(f).grid());
        Ok(Self {
            descendants,
            by_rank,
            bases,
            floor,
            blocks,
        })
    }

    fn orient(
        tree: &FactorizedTreeData,
        support: Mask,
        v: usize,
        parent: usize,
        by_rank: &mut Vec<usize>,
        descendants: &mut [Mask; MAX_VERTICES],
        q: &mut [Down; MAX_VERTICES],
    ) -> Mask {
        by_rank.push(v);
        let mut mask = bit(v);
        for (u, factor) in &tree.adj_q[v] {
            if *u != parent && support & bit(*u) != 0 {
                q[*u] = Down::from_rational(factor);
                mask |= Self::orient(tree, support, *u, v, by_rank, descendants, q);
            }
        }
        descendants[v] = mask;
        mask
    }

    fn top(&self, mut mask: Mask) -> usize {
        let mut rank = u8::MAX;
        for block in &self.blocks {
            rank = rank.min(block.top[mask as u8 as usize]);
            mask >>= BLOCK_WIDTH;
            if mask == 0 || rank == 0 {
                break;
            }
        }
        self.by_rank[rank as usize]
    }

    fn bounds(&self, mask: Mask, top: usize, has_proper: bool) -> (u128, bool, u128) {
        let mut mask = mask ^ bit(top);
        let mut raw = self.bases[top];
        let mut edges = EdgeMoments::EMPTY;
        for block in &self.blocks {
            let chunk = mask as u8 as usize;
            if chunk != 0 {
                raw = raw.mul(block.products[chunk]);
                edges = edges.merge(block.edges[chunk]);
            }
            mask >>= BLOCK_WIDTH;
            if mask == 0 {
                break;
            }
        }
        // The root split uses one edge; a distinct proper cherry pays an exact delta.
        let proper = if has_proper { edges.proper() } else { 0 };
        (raw.grid().max(self.floor), raw.mantissa != 0, proper)
    }
}

// Nonzero mantissas stay normalized until final conversion to the dyadic grid;
// small factors may later be magnified, so never clip intermediate products.
#[derive(Clone, Copy)]
pub(super) struct Down {
    mantissa: u64,
    exponent: i32,
}

impl Down {
    const ZERO: Self = Self {
        mantissa: 0,
        exponent: 0,
    };
    pub(super) const ONE: Self = Self {
        mantissa: 1 << 63,
        exponent: -63,
    };

    pub(super) fn from_rational(value: &Rational) -> Self {
        if value.numerator.is_zero() {
            return Self::ZERO;
        }
        let shift = 64 + value.denominator.bits() as i32 - value.numerator.bits() as i32;
        let raw = if shift >= 0 {
            (&value.numerator << shift as usize) / &value.denominator
        } else {
            &value.numerator / (&value.denominator << (-shift) as usize)
        };
        let trim = raw.bits() as i32 - 64;
        debug_assert!((0..=1).contains(&trim));
        let mantissa = (raw >> trim as usize)
            .to_u64()
            .expect("normalized mantissa");
        Self {
            mantissa,
            exponent: trim - shift,
        }
    }

    pub(super) fn mul(self, other: Self) -> Self {
        let product = u128::from(self.mantissa) * u128::from(other.mantissa);
        if product == 0 {
            return Self::ZERO;
        }
        let shift = 64 - product.leading_zeros();
        Self {
            mantissa: (product >> shift) as u64,
            exponent: self.exponent + other.exponent + shift as i32,
        }
    }

    pub(super) fn grid(self) -> u128 {
        if self.mantissa == 0 {
            return 0;
        }
        let shift = self.exponent + FRACTION_BITS as i32;
        match shift {
            ..=-64 => 0,
            -63..=-1 => u128::from(self.mantissa >> (-shift)),
            0..=64 => u128::from(self.mantissa) << shift,
            _ => u128::MAX,
        }
    }
}

pub(super) fn fits_factors(tree: &FactorizedTreeData, mut mask: Mask) -> bool {
    let size = |r: &Rational| r.numerator.bits().saturating_add(r.denominator.bits());
    let mut bits = tree.floor.as_ref().map_or(0, size);
    let support = mask;
    while mask != 0 {
        let v = take_vertex(&mut mask);
        bits = bits.saturating_add(size(&tree.raw_bases[v]));
        for (u, q) in &tree.adj_q[v] {
            if support & bit(*u) != 0 {
                bits = bits.saturating_add(size(q));
            }
        }
    }
    bits <= MAX_FACTOR_BITS
}

fn bit(v: usize) -> Mask {
    (1 as Mask) << v
}

fn take_vertex(mask: &mut Mask) -> usize {
    let v = mask.trailing_zeros() as usize;
    *mask &= *mask - 1;
    v
}

fn leaf(mask: Mask) -> JoinTree {
    JoinTree::Leaf(mask.trailing_zeros() as usize)
}

fn join(a: JoinTree, b: JoinTree) -> JoinTree {
    JoinTree::Join(Box::new(a), Box::new(b))
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::super::cardinality::FactorizedOracle;
    use super::super::model::{InputCase, PreparedInput};
    use super::*;

    #[test]
    fn strict_cap_uses_exact_arithmetic_after_grid_ties() {
        let case = fixture(
            &[[0, 1], [1, 2]],
            &["1", "1", "1"],
            &["1/2", "2305843009213693953/4611686018427387904"],
            None,
        );
        let root = case.graph.full;
        let deadline = SearchDeadline::new(Instant::now(), None);
        let expensive = case.card(root).unwrap() + case.card(0b110).unwrap();
        let optimum = case.card(root).unwrap() + case.card(0b011).unwrap();
        let improved = replay(&case, root, &expensive, &deadline).unwrap();
        assert!(improved.complete);
        let (cost, plan) = improved.best.unwrap();
        assert_eq!(cost, optimum);
        assert_eq!(score(&case, &plan), (root, optimum.clone(), vec![0b011]));
        let tie = replay(&case, root, &optimum, &deadline).unwrap();
        assert!(tie.complete && tie.best.is_none());
    }

    #[test]
    fn fixed_inventory_bounds_do_not_leak_between_families() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [2, 4], [3, 5]],
            &["3", "10", "4", "1", "5", "2"],
            &["1/7", "2", "1/11", "1/3", "1/43"],
            None,
        );
        let root = case.graph.full;
        let deadline = SearchDeadline::new(Instant::now(), None);
        let all = enumerate(&case, root);
        let mut minima = all
            .iter()
            .filter(|(_, s)| s.len() > 1)
            .map(|(_, s)| {
                let minimum = all
                    .iter()
                    .filter(|(_, t)| t == s)
                    .map(|(c, _)| c)
                    .min()
                    .unwrap();
                (minimum.clone(), s.clone())
            })
            .collect::<Vec<_>>();
        minima.sort_unstable();
        let (minimum, cheap) = minima.first().unwrap();
        let (maximum, expensive) = minima.last().unwrap();
        assert!(minimum < maximum);
        let inventories = [expensive.clone(), cheap.clone()];
        let outcome =
            replay_with(&case, root, maximum, &deadline, |_| 0, Some(&inventories)).unwrap();
        assert!(outcome.complete);
        assert_eq!(outcome.stats.inventories, 2);
        let (cost, tree) = outcome.best.unwrap();
        assert_eq!(&cost, minimum);
        assert_eq!(score(&case, &tree), (root, cost, cheap.clone()));
    }

    #[test]
    fn exact_replay_handles_active_floors_zeros_and_residual_supports() {
        let edges = [[0, 1], [1, 2], [2, 3], [3, 4], [3, 5]];
        let bases = ["3", "0", "9/7", "237001", "11", "2/7"];
        let factors = ["9/10", "1/3", "7", "2/19", "1/1500000000"];
        let deadline = SearchDeadline::new(Instant::now(), None);
        for floor in [None, Some("2/13")] {
            let case = fixture(&edges, &bases, &factors, floor);
            for support in (1..=case.graph.full).filter(|&s| case.graph.connected(s)) {
                let optimum = enumerate(&case, support)
                    .into_iter()
                    .map(|(c, _)| c)
                    .min()
                    .unwrap();
                let outcome = replay(&case, support, &(&optimum + 1u32), &deadline).unwrap();
                assert!(outcome.complete);
                let (cost, plan) = outcome.best.unwrap();
                assert_eq!(cost, optimum);
                let (actual_support, actual_cost, _) = score(&case, &plan);
                assert_eq!((actual_support, actual_cost), (support, cost));
            }
        }
    }

    #[test]
    fn fixed_linear_family_uses_exact_cuts_when_the_floor_is_active() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [3, 4]],
            &["2", "1000", "1", "5/2", "1"],
            &["1", "1/250", "1", "1/100"],
            Some("3"),
        );
        let root = case.graph.full;
        let seeds = [vec![0b00110]];
        let optimum = enumerate(&case, root)
            .into_iter()
            .filter(|(_, s)| *s == seeds[0])
            .map(|(cost, _)| cost)
            .min()
            .unwrap();
        let deadline = SearchDeadline::new(Instant::now(), None);
        let result = replay_with(
            &case,
            root,
            &(&optimum + 1u32),
            &deadline,
            |_| 0,
            Some(&seeds),
        )
        .unwrap();
        assert!(result.complete);
        assert_eq!(result.stats.seeded_schedules, 0);
        let (cost, plan) = result.best.unwrap();
        assert_eq!(cost, optimum);
        assert_eq!(score(&case, &plan), (root, cost, seeds[0].clone()));
    }

    #[test]
    fn physical_products_do_not_clip_before_the_last_factor() {
        let small = Down::from_rational(&Rational::parse("1e-200").unwrap());
        let large = Down::from_rational(&Rational::parse("1e200").unwrap());
        assert_eq!(small.grid(), 0);
        assert_eq!(large.grid(), u128::MAX);
        let product = small.mul(large).grid();
        let one = 1u128 << FRACTION_BITS;
        assert!(((one - 1)..=one).contains(&product));
    }

    #[test]
    fn outside_filter_keeps_every_strict_witness_of_the_declared_matching() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["1", "1", "1", "1"],
            &["1/3", "1/3", "1/3"],
            None,
        );
        let root = case.graph.full;
        let inventories = [vec![0b0011, 0b1100]];
        let optimum =
            case.card(root).unwrap() + case.card(0b0011).unwrap() + case.card(0b1100).unwrap();
        let deadline = SearchDeadline::new(Instant::now(), None);
        let improved = replay_filtered(
            &case,
            root,
            &(&optimum + 1u32),
            &deadline,
            |_| 0,
            Some(&inventories),
            |mask| {
                assert!(mask != root && mask.count_ones() > 1);
                inventories[0].contains(&mask)
            },
        )
        .unwrap();
        assert!(improved.complete);
        let (cost, plan) = improved.best.unwrap();
        assert_eq!(cost, optimum);
        assert_eq!(score(&case, &plan), (root, cost, inventories[0].clone()));

        // There is no strict witness at the exact tie, even though grid
        // rounding keeps its two cherries below the projected strict cap.
        let tied = replay_filtered(
            &case,
            root,
            &optimum,
            &deadline,
            |_| 0,
            Some(&inventories),
            |_| false,
        )
        .unwrap();
        assert!(tied.complete && tied.best.is_none());
        assert_eq!(tied.stats.filtered_cuts, 1);
    }

    #[test]
    fn one_seed_terminal_preserves_the_original_filtered_scope() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["1", "1", "1", "1"],
            &["1/3", "1/3", "1/3"],
            None,
        );
        let root = case.graph.full;
        let inventories = [vec![0b0011]];
        let optimum =
            case.card(root).unwrap() + case.card(0b0011).unwrap() + case.card(0b0111).unwrap();
        let deadline = SearchDeadline::new(Instant::now(), None);
        let outcome = replay_filtered(
            &case,
            root,
            &(&optimum + 1u32),
            &deadline,
            |_| 0,
            Some(&inventories),
            |mask| mask == 0b0011 || mask == 0b0111,
        )
        .unwrap();
        assert!(outcome.complete);
        assert_eq!(outcome.stats.seeded_schedules, 1);
        let (cost, plan) = outcome.best.unwrap();
        assert_eq!(cost, optimum);
        assert_eq!(score(&case, &plan), (root, cost, inventories[0].clone()));
    }

    #[test]
    fn expired_search_never_claims_completion() {
        let case = fixture(&[[0, 1]], &["1", "2"], &["1"], None);
        let deadline = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
        let outcome = replay(&case, case.graph.full, &BigUint::from(20u32), &deadline).unwrap();
        assert!(!outcome.complete && outcome.best.is_none());
    }

    #[test]
    fn directed_cuts_preserve_the_native_top_bit() {
        let n = Mask::BITS as usize;
        let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let case = fixture(&edges, &vec!["1"; n], &vec!["1"; n - 1], None);
        let support = (0b1111 as Mask) << (n - 4);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let outcome = replay(&case, support, &BigUint::from(4u32), &deadline).unwrap();
        assert!(outcome.complete);
        let (cost, plan) = outcome.best.unwrap();
        assert_eq!(cost, BigUint::from(3u32));
        let (actual_support, actual_cost, _) = score(&case, &plan);
        assert_eq!((actual_support, actual_cost), (support, cost));
    }

    #[test]
    fn edge_blocks_match_the_exact_scaled_formula_and_never_exceed_dp() {
        let mixed = fixture(
            &[
                [0, 8],
                [8, 1],
                [1, 2],
                [2, 3],
                [3, 4],
                [4, 5],
                [5, 6],
                [6, 7],
            ],
            &["1"; 9],
            &["1e80", "1e-80", "1/7", "3/17", "1e80", "1", "0", "2/13"],
            Some("1/19"),
        );
        let huge = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["1e90", "1", "1e80", "1"],
            &["1/3", "1", "1"],
            None,
        );
        let mut saturated = false;
        for (case, domain) in [
            (&mixed, mixed.graph.full ^ bit(7)),
            (&huge, huge.graph.full),
        ] {
            assert!(case.scale > BigUint::from(1u8));
            let tree = case.factorized_tree().unwrap();
            let grid = Grid { scale: &case.scale };
            let geometry = Geometry::new(tree, domain, &grid, |mask| {
                case.card(mask).map_err(Stop::Input)
            })
            .ok()
            .unwrap();
            let mut mask = domain;
            while mask != 0 {
                if case.graph.connected(mask) {
                    let has_proper = mask.count_ones() > 2;
                    let (_, _, actual) = geometry.bounds(mask, geometry.top(mask), has_proper);
                    if has_proper {
                        assert_eq!(actual, direct_edges(&case, mask));
                        let optimum = enumerate(case, mask)
                            .into_iter()
                            .map(|(cost, _)| cost)
                            .min()
                            .unwrap();
                        assert!(grid.to_scaled(actual) <= optimum - case.card(mask).unwrap());
                        saturated |= actual == u128::MAX;
                    } else {
                        assert_eq!(actual, 0);
                    }
                }
                mask = (mask - 1) & domain;
            }
        }
        assert!(saturated);
    }

    fn direct_edges(case: &PreparedCase<FactorizedOracle>, support: Mask) -> u128 {
        let tree = case.factorized_tree().unwrap();
        let down = |value: &BigUint| (value << FRACTION_BITS) / &case.scale;
        let mut sum = BigUint::ZERO;
        let mut max = BigUint::ZERO;
        let mut min_delta: Option<BigUint> = None;
        let mut min_card: Option<BigUint> = None;
        for u in 0..tree.n {
            for (v, lambda) in &tree.adj_lam[u] {
                let pair = bit(u) | bit(*v);
                if u >= *v || pair & support != pair {
                    continue;
                }
                let value = case.card(pair).unwrap();
                let lam = down(lambda);
                let delta = down(&(&value - lambda));
                let value = down(&value);
                sum += &lam;
                max = max.max(lam);
                min_delta = Some(match min_delta {
                    Some(best) => best.min(delta),
                    None => delta,
                });
                min_card = Some(match min_card {
                    Some(best) => best.min(value),
                    None => value,
                });
            }
        }
        ((sum - max) + min_delta.unwrap())
            .max(min_card.unwrap())
            .to_u128()
            .unwrap_or(u128::MAX)
    }

    #[test]
    fn replay_counts_exact_edge_reads_and_recovers_the_extreme_scaled_optimum() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["1"; 4],
            &["1e80", "0", "1/7"],
            Some("1/17"),
        );
        let support = case.graph.full;
        let optimum = enumerate(&case, support)
            .into_iter()
            .map(|(cost, _)| cost)
            .min()
            .unwrap();
        let deadline = SearchDeadline::new(Instant::now(), None);
        let result = replay(&case, support, &(&optimum + 1u32), &deadline).unwrap();
        assert!(result.complete);
        assert_eq!(result.stats.edge_cards, 3);
        assert!(result.stats.exact_cards >= 3);
        let (cost, plan) = result.best.unwrap();
        assert_eq!(cost, optimum);
        assert_eq!(score(&case, &plan).1, optimum);
    }

    fn enumerate(
        case: &PreparedCase<FactorizedOracle>,
        support: Mask,
    ) -> Vec<(BigUint, Vec<Mask>)> {
        match support.count_ones() {
            1 => return vec![(BigUint::ZERO, Vec::new())],
            2 => return vec![(case.card(support).unwrap(), vec![support])],
            _ => {}
        }
        let root = case.card(support).unwrap();
        let mut results = Vec::new();
        let mut a = support & (support - 1);
        while a != 0 {
            let b = support ^ a;
            if a < b && case.graph.connected(a) && case.graph.connected(b) {
                let right = enumerate(case, b);
                for (u, seeds) in enumerate(case, a) {
                    for (v, tail) in &right {
                        let mut inventory = seeds.clone();
                        inventory.extend(tail);
                        inventory.sort_unstable();
                        results.push((&root + &u + v, inventory));
                    }
                }
            }
            a = (a - 1) & support;
        }
        results
    }

    fn score(case: &PreparedCase<FactorizedOracle>, plan: &JoinTree) -> (Mask, BigUint, Vec<Mask>) {
        match plan {
            JoinTree::Leaf(v) => (bit(*v), BigUint::ZERO, Vec::new()),
            JoinTree::Join(a, b) => {
                let (s, u, mut seeds) = score(case, a);
                let (t, v, tail) = score(case, b);
                assert_eq!(s & t, 0);
                assert!(case.graph.crossing(s, t));
                let mask = s | t;
                seeds.extend(&tail);
                if mask.count_ones() == 2 {
                    seeds.push(mask);
                }
                seeds.sort_unstable();
                (mask, case.card(mask).unwrap() + u + v, seeds)
            }
        }
    }

    fn fixture(
        edges: &[[usize; 2]],
        bases: &[&str],
        factors: &[&str],
        floor: Option<&str>,
    ) -> PreparedCase<FactorizedOracle> {
        let input = InputCase {
            name: "replay-oracle".to_owned(),
            n: bases.len(),
            m: edges.len(),
            edges: edges.to_vec(),
            base_cards: Some(bases.iter().map(|base| (*base).to_owned()).collect()),
            edge_selectivities: Some(factors.iter().map(|factor| (*factor).to_owned()).collect()),
            card_floor: floor.map(str::to_owned),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            panic!("expected a factorized fixture");
        };
        case
    }
}

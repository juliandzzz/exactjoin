//! Exact, bounded completion of prescribed cherry classes on floor-free factorized trees.

use num_bigint::BigUint;
use num_traits::Zero;

use super::bushy_ikkbz::{
    chain_for_anchor_stable, ikkbz_order_from_cherry_in, normalize_block_stable,
    normalize_subtree_stable, DirectedMultipliers, IkkbzBlock,
};
use super::cardinality::FactorizedTreeData;
use super::model::{Graph, JoinTree, Mask, Rational};

#[path = "pure_wing.rs"]
mod pure_wing;

pub(crate) struct SeedLimits {
    pub(crate) max_work: usize,
    pub(crate) max_candidates: usize,
}

pub(crate) struct CherryResult {
    pub(crate) best: Option<(BigUint, JoinTree)>,
    // When complete, no plan in the requested class is cheaper than `best` or the input cap.
    pub(crate) complete: bool,
}

/// `card` returns exact cardinalities in the original scale, including on singleton supports.
/// Seeds are the complete prescribed matching, in original vertex bits.
pub(crate) fn solve_fixed_cherries(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    seeds: &[Mask],
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    complete_cherries(
        graph,
        tree,
        support,
        Class::Fixed(seeds, OperandFilters::default()),
        incumbent,
        limits,
        card,
        should_stop,
    )
}

pub(crate) fn solve_one_cherry(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    complete_cherries(
        graph,
        tree,
        support,
        Class::One,
        incumbent,
        limits,
        card,
        should_stop,
    )
}

pub(crate) fn solve_two_cherries(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    complete_cherries(
        graph,
        tree,
        support,
        Class::Two,
        incumbent,
        limits,
        card,
        should_stop,
    )
}

/// The completed outside chart must admit every proper nonsingleton support of every
/// plan with `seeds` and cost strictly below `incumbent`. The callback sees physical masks.
#[cfg(test)]
pub(crate) fn solve_filtered_cherries(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    seeds: &[Mask],
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
    eligible: impl Fn(Mask) -> bool,
) -> Result<CherryResult, String> {
    complete_cherries(
        graph,
        tree,
        support,
        Class::Fixed(seeds, OperandFilters::supports_only(Some(&eligible))),
        incumbent,
        limits,
        card,
        should_stop,
    )
}

/// Like `solve_filtered_cherries`. The completed outside chart must also admit every
/// physical one-seed operand of a bushy junction in each strict improving plan.
pub(crate) fn solve_junction_cherries(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    seeds: &[Mask],
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
    eligible: impl Fn(Mask) -> bool,
    pure_operand: impl Fn(Mask) -> bool,
) -> Result<CherryResult, String> {
    complete_cherries(
        graph,
        tree,
        support,
        Class::Fixed(
            seeds,
            OperandFilters {
                supports: Some(&eligible),
                junctions: Some(&pure_operand),
            },
        ),
        incumbent,
        limits,
        card,
        should_stop,
    )
}

/// `operands` must contain one physical child of the lowest H1+H1 split of every
/// strict improver with this matching. Each candidate is contracted on its own.
pub(crate) fn solve_lowest_operands(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    seeds: &[Mask],
    operands: &[Mask],
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    if seeds.len() != 3 {
        return Err("lowest-junction completion requires exactly three seeds".to_owned());
    }
    complete_cherries(
        graph,
        tree,
        support,
        Class::Lowest(seeds, operands),
        incumbent,
        limits,
        card,
        should_stop,
    )
}

/// Feasible-only probe: try mandatory-path operands at each affordable pair and cut.
pub(crate) fn solve_two_cherry_scout(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    incumbent: &BigUint,
    limits: SeedLimits,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    let mut result = complete_cherries(
        graph,
        tree,
        support,
        Class::TwoScout,
        incumbent,
        limits,
        card,
        should_stop,
    )?;
    result.complete = false;
    Ok(result)
}

type OperandFilter<'a> = Option<&'a dyn Fn(Mask) -> bool>;

fn admits(filter: OperandFilter<'_>, support: Mask) -> bool {
    filter.is_none_or(|eligible| eligible(support))
}

#[derive(Clone, Copy, Default)]
struct OperandFilters<'a> {
    supports: OperandFilter<'a>,
    junctions: OperandFilter<'a>,
}

impl<'a> OperandFilters<'a> {
    #[cfg(test)]
    fn supports_only(supports: OperandFilter<'a>) -> Self {
        Self {
            supports,
            junctions: None,
        }
    }

    fn admits_junction(self, operand: Mask) -> bool {
        admits(self.junctions, operand) && admits(self.supports, operand)
    }
}

#[derive(Clone, Copy)]
enum PairMode<'a> {
    Exact(OperandFilters<'a>),
    Scout,
}

#[derive(Clone, Copy)]
enum Class<'a> {
    One,
    Two,
    TwoScout,
    Fixed(&'a [Mask], OperandFilters<'a>),
    Lowest(&'a [Mask], &'a [Mask]),
}

fn complete_cherries(
    graph: &Graph,
    factors: &FactorizedTreeData,
    support: Mask,
    class: Class<'_>,
    incumbent: &BigUint,
    limits: SeedLimits,
    mut card: impl FnMut(Mask) -> Result<BigUint, String>,
    mut should_stop: impl FnMut() -> bool,
) -> Result<CherryResult, String> {
    if support == 0 || support & !graph.full != 0 || !graph.connected(support) {
        return Err("cherry completion requires a connected support".to_owned());
    }
    let tree = TreeView {
        adjacency: &graph.adjacency,
        adj_q: &factors.adj_q,
    };
    let (count, seeds, filter) = match class {
        Class::One => (1, &[][..], OperandFilters::default()),
        Class::Two | Class::TwoScout => (2, &[][..], OperandFilters::default()),
        Class::Fixed(seeds, _) | Class::Lowest(seeds, _) => {
            let filter = match class {
                Class::Fixed(_, filter) => filter,
                _ => OperandFilters::default(),
            };
            if !(1..=3).contains(&seeds.len()) {
                return Err("fixed cherry completion requires one, two, or three seeds".to_owned());
            }
            let mut used = 0;
            for &seed in seeds {
                if seed.count_ones() != 2
                    || seed & !support != 0
                    || seed & used != 0
                    || !graph.connected(seed)
                {
                    return Err(
                        "prescribed cherries must be disjoint edges inside the support".to_owned(),
                    );
                }
                used |= seed;
            }
            (seeds.len() as u32, seeds, filter)
        }
    };
    let empty = |complete| {
        Ok(CherryResult {
            best: None,
            complete,
        })
    };
    if support.count_ones() < 2 * count {
        return empty(true);
    }
    if support & !factors.floor_free_mask != 0
        || limits.max_work == 0
        || limits.max_candidates == 0
        || should_stop()
    {
        return empty(false);
    }
    if count != 2
        && vertices(support).any(|u| {
            factors.raw_bases[u].numerator.is_zero()
                || factors.adj_q[u]
                    .iter()
                    .any(|(v, q)| support & bit(*v) != 0 && q.numerator.is_zero())
        })
    {
        return empty(false);
    }
    let mut work = Work {
        limits,
        should_stop: &mut should_stop,
    };
    let pair_mode = if matches!(class, Class::TwoScout) {
        PairMode::Scout
    } else {
        PairMode::Exact(filter)
    };
    match (count, seeds) {
        (1, _) => search_one(
            tree,
            support,
            seeds.first().copied(),
            incumbent,
            &mut card,
            &mut work,
            filter.supports,
        ),
        (2, []) => search_pairs(
            tree, support, None, incumbent, &mut card, &mut work, pair_mode,
        ),
        (2, &[a, b]) => search_pairs(
            tree,
            support,
            Some([a, b]),
            incumbent,
            &mut card,
            &mut work,
            pair_mode,
        ),
        (3, &[a, b, c]) => {
            if let Class::Lowest(_, operands) = class {
                pure_wing::search_lowest(
                    graph,
                    tree,
                    support,
                    [a, b, c],
                    operands,
                    incumbent,
                    &mut card,
                    &mut work,
                )
            } else {
                pure_wing::search(
                    tree,
                    support,
                    [a, b, c],
                    incumbent,
                    &mut card,
                    &mut work,
                    filter,
                )
            }
        }
        _ => unreachable!("validated cherry class"),
    }
}

#[derive(Clone, Copy)]
struct TreeView<'a> {
    adjacency: &'a [Mask],
    adj_q: &'a DirectedMultipliers,
}

struct Work<'a> {
    limits: SeedLimits,
    should_stop: &'a mut dyn FnMut() -> bool,
}

impl Work<'_> {
    fn take_work(&mut self) -> bool {
        if self.limits.max_work == 0 || (self.should_stop)() {
            return false;
        }
        self.limits.max_work -= 1;
        true
    }

    fn take_candidate(&mut self) -> bool {
        if self.limits.max_candidates == 0 || !self.take_work() {
            return false;
        }
        self.limits.max_candidates -= 1;
        true
    }
}

fn search_one(
    tree: TreeView<'_>,
    support: Mask,
    seed: Option<Mask>,
    incumbent: &BigUint,
    card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    work: &mut Work<'_>,
    filter: OperandFilter<'_>,
) -> Result<CherryResult, String> {
    let mut result = CherryResult {
        best: None,
        complete: true,
    };
    let root_cost = card(support)?;
    if incumbent <= &root_cost {
        return Ok(result);
    }
    let all: Vec<_>;
    let seeds = match &seed {
        Some(seed) => std::slice::from_ref(seed),
        None => {
            all = cuts(tree.adjacency, support)
                .iter()
                .map(Cut::edge)
                .collect();
            &all
        }
    };
    for &seed in seeds {
        if !work.take_candidate() {
            result.complete = false;
            break;
        }
        let cap = result.best.as_ref().map_or(incumbent, |(cost, _)| cost);
        if let Some(best) = linear_cherry(tree.adj_q, support, seed, &root_cost, cap, card, filter)?
        {
            result.best = Some(best);
        }
    }
    Ok(result)
}

fn linear_cherry(
    adj_q: &DirectedMultipliers,
    support: Mask,
    seed: Mask,
    root_cost: &BigUint,
    cap: &BigUint,
    card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    filter: OperandFilter<'_>,
) -> Result<Option<(BigUint, JoinTree)>, String> {
    let mut total = root_cost.clone();
    if support == seed {
        return Ok((total < *cap).then(|| (total, cherry_tree(seed))));
    }
    let mut mask = seed;
    if !admits(filter, mask) {
        return Ok(None);
    }
    total += card(mask)?;
    if total >= *cap {
        return Ok(None);
    }
    let order = ikkbz_order_from_cherry_in(adj_q, support, seed, None);
    for &v in &order {
        mask |= bit(v);
        if mask == support {
            break;
        }
        if !admits(filter, mask) {
            return Ok(None);
        }
        total += card(mask)?;
        if total >= *cap {
            return Ok(None);
        }
    }
    debug_assert_eq!(mask, support);
    Ok(Some((total, append_leaves(cherry_tree(seed), order))))
}

fn search_pairs(
    tree: TreeView<'_>,
    support: Mask,
    seeds: Option<[Mask; 2]>,
    incumbent: &BigUint,
    card: impl FnMut(Mask) -> Result<BigUint, String>,
    work: &mut Work<'_>,
    mode: PairMode<'_>,
) -> Result<CherryResult, String> {
    let mut card = card;
    let root_cost = card(support)?;
    if incumbent <= &root_cost {
        return Ok(CherryResult {
            best: None,
            complete: true,
        });
    }
    let mut search = PairSearch {
        tree,
        support,
        residual: incumbent - &root_cost,
        root_cost,
        work,
        mode,
        card,
        best: None,
    };
    let complete = search.run(seeds)?;
    Ok(CherryResult {
        best: search
            .best
            .map(|plan| (search.residual + search.root_cost, plan)),
        complete,
    })
}

struct PairSearch<'tree, 'work, 'stop, C> {
    tree: TreeView<'tree>,
    support: Mask,
    residual: BigUint,
    root_cost: BigUint,
    work: &'work mut Work<'stop>,
    mode: PairMode<'tree>,
    card: C,
    best: Option<JoinTree>,
}

impl<C> PairSearch<'_, '_, '_, C>
where
    C: FnMut(Mask) -> Result<BigUint, String>,
{
    fn run(&mut self, seeds: Option<[Mask; 2]>) -> Result<bool, String> {
        let cuts = cuts(self.tree.adjacency, self.support);
        if let Some([a, b]) = seeds {
            if !self.work.take_work() {
                return Ok(false);
            }
            let a = Cherry {
                mask: a,
                cost: (self.card)(a)?,
            };
            let b = Cherry {
                mask: b,
                cost: (self.card)(b)?,
            };
            let cost = &a.cost + &b.cost;
            return self.score_pair(&cuts, &a, &b, &cost);
        }
        let mut cherries = Vec::with_capacity(cuts.len());
        for cut in &cuts {
            if !self.work.take_work() {
                return Ok(false);
            }
            let mask = cut.edge();
            let cost = (self.card)(mask)?;
            if cost < self.residual {
                cherries.push(Cherry { mask, cost });
            }
        }
        cherries.sort_unstable_by(|a, b| a.cost.cmp(&b.cost).then_with(|| a.mask.cmp(&b.mask)));
        for (i, a) in cherries.iter().enumerate() {
            for b in &cherries[i + 1..] {
                let cost = &a.cost + &b.cost;
                if cost >= self.residual {
                    break;
                }
                if !self.work.take_work() {
                    return Ok(false);
                }
                if a.mask & b.mask == 0 && !self.score_pair(&cuts, a, b, &cost)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn score_pair(
        &mut self,
        cuts: &[Cut],
        a: &Cherry,
        b: &Cherry,
        pair_cost: &BigUint,
    ) -> Result<bool, String> {
        let mut hull = a.mask | b.mask;
        let mut between = Vec::new();
        for cut in cuts {
            if cut.component & a.mask == a.mask && cut.component & b.mask == 0 {
                hull |= cut.edge();
                between.push((cut.component, cut.inside, cut.outside));
            } else if cut.component & b.mask == b.mask && cut.component & a.mask == 0 {
                hull |= cut.edge();
                between.push((self.support ^ cut.component, cut.outside, cut.inside));
            }
        }
        for (left, endpoint_a, endpoint_b) in between {
            if pair_cost >= &self.residual {
                break;
            }
            if !self.work.take_work() {
                return Ok(false);
            }
            let right = self.support ^ left;
            let a = Side {
                mask: left,
                mandatory: left & hull,
                endpoint: endpoint_a,
                cherry: a,
            };
            let b = Side {
                mask: right,
                mandatory: right & hull,
                endpoint: endpoint_b,
                cherry: b,
            };
            if !self.score_cut(a, b, pair_cost)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn score_cut<'a>(
        &mut self,
        mut small: Side<'a>,
        mut flexible: Side<'a>,
        pair_cost: &BigUint,
    ) -> Result<bool, String> {
        let PairMode::Exact(filter) = self.mode else {
            return self.scout_cut(&small, &flexible, pair_cost);
        };
        let mut small_forests = anchor_forests(self.tree.adjacency, small.mask, small.mandatory);
        let mut flexible_forests =
            anchor_forests(self.tree.adjacency, flexible.mask, flexible.mandatory);
        let size = |side: &Side<'_>, forests: &[(usize, Mask)]| {
            (
                prefix_volume(
                    forests
                        .iter()
                        .map(|(_, forest)| u128::from(forest.count_ones() + 1)),
                ),
                side.mask.count_ones(),
            )
        };
        if size(&small, &small_forests) > size(&flexible, &flexible_forests) {
            std::mem::swap(&mut small, &mut flexible);
            std::mem::swap(&mut small_forests, &mut flexible_forests);
        }
        let base = self.junction_base(&flexible)?;
        for selected in Prefixes::new(self.tree.adj_q, small.mandatory, &small_forests) {
            if pair_cost >= &self.residual {
                break;
            }
            if !self.work.take_candidate() {
                return Ok(false);
            }
            // A no-worse normalized H2 solution still has its selected operand in the
            // outside chart. Minor callers lift it before querying the original chart.
            if !filter.admits_junction(selected) {
                continue;
            }
            self.score_candidate(&small, &flexible, selected, &base, pair_cost)?;
        }
        Ok(true)
    }

    fn scout_cut(
        &mut self,
        left: &Side<'_>,
        right: &Side<'_>,
        pair_cost: &BigUint,
    ) -> Result<bool, String> {
        for (small, flexible) in [(left, right), (right, left)] {
            if pair_cost >= &self.residual {
                break;
            }
            if !self.work.take_candidate() {
                return Ok(false);
            }
            let base = self.junction_base(flexible)?;
            self.score_candidate(small, flexible, small.mandatory, &base, pair_cost)?;
        }
        Ok(true)
    }

    fn junction_base(&mut self, flexible: &Side<'_>) -> Result<BigUint, String> {
        if flexible.mandatory == flexible.cherry.mask {
            Ok(flexible.cherry.cost.clone())
        } else {
            (self.card)(flexible.mandatory)
        }
    }

    fn score_candidate(
        &mut self,
        small: &Side<'_>,
        flexible: &Side<'_>,
        selected: Mask,
        flexible_base: &BigUint,
        pair_cost: &BigUint,
    ) -> Result<(), String> {
        let small_order =
            ikkbz_order_from_cherry_in(self.tree.adj_q, selected, small.cherry.mask, None);
        let mut total = pair_cost.clone();
        let mut mask = small.cherry.mask;
        for &v in &small_order {
            mask |= Mask::from(1u8) << v;
            total += (self.card)(mask)?;
            if total >= self.residual {
                return Ok(());
            }
        }
        let event = self.junction_block(small, flexible, selected, flexible_base)?;
        let order = ikkbz_order_from_cherry_in(
            self.tree.adj_q,
            flexible.mask,
            flexible.cherry.mask,
            Some((flexible.endpoint, event)),
        );
        let mut mask = flexible.cherry.mask;
        for &v in &order {
            mask |= if v == small.endpoint {
                selected
            } else {
                Mask::from(1u8) << v
            };
            if mask != self.support {
                total += (self.card)(mask)?;
                if total >= self.residual {
                    return Ok(());
                }
            }
        }
        debug_assert_eq!(mask, self.support);
        let mut small_plan = Some(append_leaves(cherry_tree(small.cherry.mask), small_order));
        let plan = order
            .into_iter()
            .fold(cherry_tree(flexible.cherry.mask), |plan, v| {
                let next = if v == small.endpoint {
                    small_plan.take().expect("one synthetic junction per order")
                } else {
                    JoinTree::Leaf(v)
                };
                join(plan, next)
            });
        self.residual = total;
        self.best = Some(plan);
        Ok(())
    }

    fn junction_block(
        &mut self,
        small: &Side<'_>,
        flexible: &Side<'_>,
        selected: Mask,
        flexible_base: &BigUint,
    ) -> Result<IkkbzBlock, String> {
        // Any feasible flexible input to the junction contains its mandatory path. If that
        // path already has zero product, the junction and its descendants act on zero.
        let q = if flexible_base.is_zero() {
            Rational::zero()
        } else {
            let joined = selected | flexible.mandatory;
            let cost = if joined == self.support {
                self.root_cost.clone()
            } else {
                (self.card)(joined)?
            };
            Rational::new(cost, flexible_base.clone()).expect("nonzero flexible cardinality")
        };
        // The unselected components originally attach to `selected`; only the junction makes
        // them available. Keep each component's original multiplier from its real parent.
        let excluded = small.mask & !selected;
        let mut children = Vec::new();
        if excluded != 0 {
            for u in vertices(selected) {
                for (v, q_v) in &self.tree.adj_q[u] {
                    if excluded & (Mask::from(1u8) << *v) != 0 {
                        children.push(normalize_subtree_stable(
                            self.tree.adj_q,
                            excluded,
                            u,
                            *v,
                            q_v,
                        ));
                    }
                }
            }
        }
        Ok(normalize_block_stable(small.endpoint, &q, children))
    }
}

struct Cherry {
    mask: Mask,
    cost: BigUint,
}

struct Side<'a> {
    mask: Mask,
    mandatory: Mask,
    endpoint: usize,
    cherry: &'a Cherry,
}

struct Cut {
    component: Mask,
    inside: usize,
    outside: usize,
}

impl Cut {
    fn edge(&self) -> Mask {
        (Mask::from(1u8) << self.inside) | (Mask::from(1u8) << self.outside)
    }
}

fn cuts(adjacency: &[Mask], support: Mask) -> Vec<Cut> {
    let mut edges = Vec::with_capacity(support.count_ones() as usize - 1);
    collect_cuts(
        adjacency,
        support,
        support.trailing_zeros() as usize,
        usize::MAX,
        &mut edges,
    );
    edges
}

fn bit(vertex: usize) -> Mask {
    Mask::from(1u8) << vertex
}

fn collect_cuts(
    adjacency: &[Mask],
    support: Mask,
    u: usize,
    parent: usize,
    cuts: &mut Vec<Cut>,
) -> Mask {
    let mut component = Mask::from(1u8) << u;
    for v in vertices(adjacency[u] & support).filter(|&v| v != parent) {
        let branch = collect_cuts(adjacency, support, v, u, cuts);
        cuts.push(Cut {
            component: branch,
            inside: v,
            outside: u,
        });
        component |= branch;
    }
    component
}

fn anchor_forests(adjacency: &[Mask], side: Mask, mandatory: Mask) -> Vec<(usize, Mask)> {
    let mut unassigned = side & !mandatory;
    let mut forests = Vec::new();
    for anchor in vertices(mandatory) {
        if unassigned == 0 {
            break;
        }
        let mut frontier = adjacency[anchor] & unassigned;
        let mut forest = frontier;
        unassigned &= !frontier;
        while frontier != 0 {
            let u = frontier.trailing_zeros() as usize;
            frontier &= frontier - 1;
            let next = adjacency[u] & unassigned;
            frontier |= next;
            forest |= next;
            unassigned &= !next;
        }
        if forest != 0 {
            forests.push((anchor, forest));
        }
    }
    debug_assert_eq!(unassigned, 0);
    forests
}

// For disjoint optional forests, each of size k, the radix is at most k + 1 <= 2^k.
// A side contains its mandatory cherry, so the exact product is at most 2^(Mask::BITS - 2).
fn prefix_volume(counts: impl Iterator<Item = u128>) -> u128 {
    counts.product()
}

struct Prefixes {
    mandatory: Mask,
    by_anchor: Vec<Vec<Mask>>,
    indices: std::ops::Range<u128>,
}

impl Prefixes {
    fn new(adj_q: &DirectedMultipliers, mandatory: Mask, forests: &[(usize, Mask)]) -> Self {
        // Fix the opposite operand and schedule this side with its junction as an extra
        // child on the mandatory path. No optional component changes its local normalization.
        // At every IKKBZ pool, the chosen local block is the minimum eligible local block
        // (rank, first vertex), so projecting that schedule to an anchor gives this chain.
        // The vertices below the junction therefore form one prefix per anchor, not one
        // common prefix across the whole side.
        let by_anchor: Vec<Vec<Mask>> = forests
            .iter()
            .map(|&(anchor, mask)| {
                let blocks = chain_for_anchor_stable(adj_q, anchor, mask);
                let mut prefixes = Vec::with_capacity(blocks.len() + 1);
                let mut selected = 0;
                prefixes.push(0);
                for block in blocks {
                    for v in block.verts {
                        selected |= Mask::from(1u8) << v;
                    }
                    prefixes.push(selected);
                }
                prefixes
            })
            .collect();
        let volume = prefix_volume(by_anchor.iter().map(|prefixes| prefixes.len() as u128));
        Self {
            mandatory,
            by_anchor,
            indices: 0..volume,
        }
    }
}

impl Iterator for Prefixes {
    type Item = Mask;

    fn next(&mut self) -> Option<Mask> {
        let mut index = self.indices.next()?;
        let mut mask = self.mandatory;
        for prefixes in &self.by_anchor {
            let choices = prefixes.len() as u128;
            mask |= prefixes[(index % choices) as usize];
            index /= choices;
        }
        Some(mask)
    }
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

fn cherry_tree(mask: Mask) -> JoinTree {
    let mut ends = vertices(mask);
    join(
        JoinTree::Leaf(ends.next().unwrap()),
        JoinTree::Leaf(ends.next().unwrap()),
    )
}

fn append_leaves(initial: JoinTree, order: Vec<usize>) -> JoinTree {
    order
        .into_iter()
        .fold(initial, |plan, v| join(plan, JoinTree::Leaf(v)))
}

fn join(a: JoinTree, b: JoinTree) -> JoinTree {
    JoinTree::Join(Box::new(a), Box::new(b))
}

#[cfg(test)]
mod tests {
    use super::super::cardinality::FactorizedOracle;
    use super::super::model::{validate_plan, InputCase, PreparedCase, PreparedInput};
    use super::*;

    #[test]
    fn top_four_vertices_form_an_exact_two_cherry_plan() {
        let n = Mask::BITS as usize;
        let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let case = fixture(&edges, &vec!["1"; n], &vec!["1"; n - 1]);
        let support = Mask::from(0b1111u8) << (n - 4);
        let result = solve_two_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            support,
            &(&case.scale * 4u32),
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: usize::MAX,
            },
            |mask| case.card(mask),
            || false,
        )
        .unwrap();
        assert!(result.complete);
        let (cost, plan) = result.best.unwrap();
        assert_eq!(cost, &case.scale * 3u32);
        let first = cherry_tree(Mask::from(0b11u8) << (n - 4));
        let second = cherry_tree(Mask::from(0b11u8) << (n - 2));
        assert!(plan == join(first.clone(), second.clone()) || plan == join(second, first));
    }

    #[test]
    fn prefix_volume_is_exact_above_the_old_limit() {
        // Forty-two mandatory anchors with two optional vertices each fit in 126 vertices.
        assert_eq!(prefix_volume(std::iter::repeat_n(3, 42)), 3u128.pow(42));
    }

    #[test]
    fn capped_search_keeps_witness_and_full_search_checks_the_other_ideal() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [1, 4], [2, 5]],
            &["1", "100", "100", "1", "1", "2"],
            &["1/100", "1", "1/20", "1/10", "1"],
        );
        let limited = solve(&case, 20, 1);
        assert!(!limited.complete);
        assert_witness(&case, limited, "25/2");

        let complete = solve(&case, 20, usize::MAX);
        assert!(complete.complete);
        assert_witness(&case, complete, "38/5");
    }

    #[test]
    fn a_zero_flexible_cherry_keeps_the_junction_and_its_children_feasible() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [1, 4], [2, 5], [2, 6]],
            &["1", "100", "100", "1", "1", "2", "2"],
            &["1/100", "1", "0", "1/10", "1", "1"],
        );
        let result = solve(&case, 2, usize::MAX);
        assert!(result.complete);
        assert_witness(&case, result, "1");
    }

    #[test]
    fn tied_event_keeps_canonical_local_order_and_independent_anchor_prefixes() {
        let case = fixture(
            &[[1, 6], [1, 5], [1, 4], [1, 2], [2, 3], [0, 1], [0, 7]],
            &["1"; 8],
            &["1"; 7],
        );
        let tree = case.factorized_tree().unwrap();
        let cherry = Cherry {
            mask: 0b11,
            cost: BigUint::from(1u8),
        };
        let side = Side {
            mask: case.graph.full ^ (1 << 4),
            mandatory: cherry.mask,
            endpoint: 1,
            cherry: &cherry,
        };
        let forests = anchor_forests(&case.graph.adjacency, side.mask, side.mandatory);
        let prefixes: Vec<_> = Prefixes::new(&tree.adj_q, side.mandatory, &forests).collect();
        assert_eq!(prefixes.len(), 8);
        assert!(prefixes.contains(&(cherry.mask | (1 << 7))));
        assert!(prefixes.contains(&(cherry.mask | (3 << 2))));
        assert!(!prefixes.contains(&(cherry.mask | (1 << 2))));

        let event = normalize_block_stable(4, &Rational::one(), Vec::new());
        let order =
            ikkbz_order_from_cherry_in(&tree.adj_q, side.mask, cherry.mask, Some((1, event)));
        assert_eq!(order, vec![2, 3, 4, 5, 6, 7]);
    }

    #[test]
    fn fixed_triple_lifts_an_optimal_original_witness_and_respects_the_cap() {
        let case = fixture(
            &[
                [0, 1],
                [1, 2],
                [2, 3],
                [2, 4],
                [4, 5],
                [5, 6],
                [4, 7],
                [7, 8],
                [8, 9],
            ],
            &["5", "2", "11", "7", "13", "3", "2", "17", "19", "23"],
            &["1/5", "1/2", "2", "1/5", "3", "1/2", "1/2", "1/5", "1/2"],
        );
        let seeds = [bit(0) | bit(1), bit(5) | bit(6), bit(8) | bit(9)];
        let run = |cap: &BigUint, max_candidates| {
            solve_fixed_cherries(
                &case.graph,
                case.factorized_tree().unwrap(),
                case.graph.full,
                &seeds,
                cap,
                SeedLimits {
                    max_work: usize::MAX,
                    max_candidates,
                },
                |mask| case.card(mask),
                || false,
            )
            .unwrap()
        };
        let cap = &case.scale * 2_000_000u32;
        let exhausted = run(&cap, 1);
        assert!(!exhausted.complete);
        assert!(exhausted.best.is_none());

        let optimum = run(&cap, usize::MAX);
        assert!(optimum.complete);
        let (cost, plan) = optimum.best.unwrap();
        assert_eq!(case.original_value(&cost).to_string_exact(), "67170461/50");
        assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
        assert_eq!(cherry_masks(&plan), seeds);

        let tied = run(&cost, usize::MAX);
        assert!(tied.complete);
        assert!(tied.best.is_none());

        let run_filtered = |cap: &BigUint, eligible: &dyn Fn(Mask) -> bool| {
            solve_filtered_cherries(
                &case.graph,
                case.factorized_tree().unwrap(),
                case.graph.full,
                &seeds,
                cap,
                SeedLimits {
                    max_work: usize::MAX,
                    max_candidates: usize::MAX,
                },
                |mask| case.card(mask),
                || false,
                eligible,
            )
            .unwrap()
        };
        let all = run_filtered(&cap, &|_| true);
        assert!(all.complete);
        assert_eq!(all.best.unwrap().0, cost);

        let tested = std::cell::Cell::new(0);
        let empty = run_filtered(&cost, &|_| {
            tested.set(tested.get() + 1);
            false
        });
        assert!(tested.get() > 0);
        assert!(empty.complete);
        assert!(empty.best.is_none());

        // Every strict improver at this cap is enumerated without schedule normalization.
        let strict_cap = &cost + 1u32;
        let proofs = enumerate_footprints(&case, case.graph.full, &seeds, &strict_cap);
        assert_eq!(proofs.len(), 1);
        let physical = run_filtered(&strict_cap, &|mask| {
            assert_ne!(mask, case.graph.full);
            assert!(mask.count_ones() >= 2);
            assert!(seeds
                .iter()
                .all(|seed| mask & seed == 0 || mask & seed == *seed));
            proofs.iter().any(|(_, supports)| supports.contains(&mask))
        });
        assert!(physical.complete);
        let (filtered_cost, filtered_plan) = physical.best.unwrap();
        assert_eq!(filtered_cost, cost);
        assert_eq!(
            validate_plan(&case, &filtered_plan).unwrap().scaled_cost,
            cost
        );
        assert_eq!(cherry_masks(&filtered_plan), seeds);

        // The unique strict improver has only these three one-seed junction children.
        let pure_operands = [0b0000001111, 0b0001110000, 0b1110000000];
        let junction_filtered = solve_junction_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            case.graph.full,
            &seeds,
            &strict_cap,
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: usize::MAX,
            },
            |mask| case.card(mask),
            || false,
            |mask| proofs.iter().any(|(_, supports)| supports.contains(&mask)),
            |mask| {
                assert_eq!(seeds.iter().filter(|&&seed| mask & seed == seed).count(), 1);
                pure_operands.contains(&mask)
            },
        )
        .unwrap();
        assert!(junction_filtered.complete);
        let (junction_cost, junction_plan) = junction_filtered.best.unwrap();
        assert_eq!(junction_cost, cost);
        assert_eq!(
            validate_plan(&case, &junction_plan).unwrap().scaled_cost,
            cost
        );

        let lowest_operands = [0b0000000111, 0b0000001111];
        let run_lowest = |max_candidates| {
            solve_lowest_operands(
                &case.graph,
                case.factorized_tree().unwrap(),
                case.graph.full,
                &seeds,
                &lowest_operands,
                &strict_cap,
                SeedLimits {
                    max_work: usize::MAX,
                    max_candidates,
                },
                |mask| case.card(mask),
                || false,
            )
            .unwrap()
        };
        assert!(!run_lowest(1).complete);
        let lowest = run_lowest(usize::MAX);
        assert!(lowest.complete);
        let (lowest_cost, lowest_plan) = lowest.best.unwrap();
        assert_eq!(lowest_cost, cost);
        assert_eq!(
            validate_plan(&case, &lowest_plan).unwrap().scaled_cost,
            cost
        );
        assert_eq!(cherry_masks(&lowest_plan), seeds);
    }

    #[test]
    fn lowest_junction_can_append_a_singleton_before_meeting_the_third_seed() {
        let edges: Vec<_> = (0..6).map(|v| [v, v + 1]).collect();
        let case = fixture(&edges, &["1/10", "1", "1", "1", "1", "10", "1"], &["1"; 6]);
        let seeds = [0b0000011, 0b0001100, 0b1100000];
        let cap = &case.scale * 13u32;
        let strict = enumerate_footprints(&case, case.graph.full, &seeds, &cap);
        assert_eq!(strict.len(), 1);
        let (cost, supports) = &strict[0];
        assert_eq!(case.original_value(cost).to_string_exact(), "123/10");
        assert!(supports.contains(&0b0001111));
        assert!(supports.contains(&0b0011111));

        let completed = solve_lowest_operands(
            &case.graph,
            case.factorized_tree().unwrap(),
            case.graph.full,
            &seeds,
            &[0b0000011],
            &cap,
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: usize::MAX,
            },
            |mask| case.card(mask),
            || false,
        )
        .unwrap();
        assert!(completed.complete);
        let (value, witness) = completed.best.unwrap();
        assert_eq!(&value, cost);
        assert_eq!(validate_plan(&case, &witness).unwrap().scaled_cost, value);
        assert_eq!(cherry_masks(&witness), seeds);
    }

    fn enumerate_footprints(
        case: &PreparedCase<FactorizedOracle>,
        support: Mask,
        seeds: &[Mask],
        cap: &BigUint,
    ) -> Vec<(BigUint, Vec<Mask>)> {
        if support.is_power_of_two() {
            return vec![(BigUint::zero(), Vec::new())];
        }
        let root = case.card(support).unwrap();
        if root >= *cap {
            return Vec::new();
        }
        if support.count_ones() == 2 {
            return if seeds.contains(&support) {
                vec![(root, vec![support])]
            } else {
                Vec::new()
            };
        }
        let mut proofs = Vec::new();
        for cut in cuts(&case.graph.adjacency, support) {
            let left = cut.component;
            let right = support ^ left;
            if seeds
                .iter()
                .any(|seed| left & seed != 0 && right & seed != 0)
            {
                continue;
            }
            let remaining = cap - &root;
            let l = enumerate_footprints(case, left, seeds, &remaining);
            let r = enumerate_footprints(case, right, seeds, &remaining);
            for (lc, ls) in &l {
                for (rc, rs) in &r {
                    let cost = &root + lc + rc;
                    if cost < *cap {
                        let footprints = std::iter::once(support)
                            .chain(ls.iter().copied())
                            .chain(rs.iter().copied())
                            .collect();
                        proofs.push((cost, footprints));
                    }
                }
            }
        }
        proofs
    }

    #[test]
    fn pair_scout_keeps_a_feasible_witness_without_claiming_completion() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [1, 4], [2, 5]],
            &["1", "100", "100", "1", "1", "2"],
            &["1/100", "1", "1/20", "1/10", "1"],
        );
        let cap = &case.scale * 20u32;
        let result = solve_two_cherry_scout(
            &case.graph,
            case.factorized_tree().unwrap(),
            case.graph.full,
            &cap,
            SeedLimits {
                max_work: 100,
                max_candidates: 20,
            },
            |mask| case.card(mask),
            || false,
        )
        .unwrap();
        assert!(!result.complete);
        let (cost, plan) = result.best.unwrap();
        assert!(cost < cap);
        assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
        assert_eq!(cherry_masks(&plan).len(), 2);
    }

    fn cherry_masks(plan: &JoinTree) -> Vec<Mask> {
        fn collect(plan: &JoinTree, out: &mut Vec<Mask>) {
            if let JoinTree::Join(a, b) = plan {
                if let (JoinTree::Leaf(u), JoinTree::Leaf(v)) = (&**a, &**b) {
                    out.push(bit(*u) | bit(*v));
                } else {
                    collect(a, out);
                    collect(b, out);
                }
            }
        }
        let mut seeds = Vec::new();
        collect(plan, &mut seeds);
        seeds.sort_unstable();
        seeds
    }

    fn solve(
        case: &PreparedCase<FactorizedOracle>,
        incumbent: u32,
        max_candidates: usize,
    ) -> CherryResult {
        solve_two_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            case.graph.full,
            &(&case.scale * incumbent),
            SeedLimits {
                max_work: usize::MAX,
                max_candidates,
            },
            |mask| case.card(mask),
            || false,
        )
        .unwrap()
    }

    fn assert_witness(case: &PreparedCase<FactorizedOracle>, result: CherryResult, expected: &str) {
        let (cost, plan) = result.best.expect("improving two-cherry plan");
        assert_eq!(validate_plan(case, &plan).unwrap().scaled_cost, cost);
        assert_eq!(case.original_value(&cost).to_string_exact(), expected);
    }

    pub(super) fn fixture(
        edges: &[[usize; 2]],
        bases: &[&str],
        factors: &[&str],
    ) -> PreparedCase<FactorizedOracle> {
        let input = InputCase {
            name: "fixed-small-side".to_owned(),
            n: bases.len(),
            m: edges.len(),
            edges: edges.to_vec(),
            base_cards: Some(bases.iter().map(|base| (*base).to_owned()).collect()),
            edge_selectivities: Some(factors.iter().map(|factor| (*factor).to_owned()).collect()),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!("factorized fixture");
        };
        case
    }
}

//! Rooted size-and-color relaxation for factorized trees.

use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::model::{Graph, JoinTree, Mask, PreparedCase, Rational, SearchDeadline};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::borrow::Borrow;
use std::collections::{btree_map::Entry, BTreeMap};

const FRACTION_BITS: usize = 112;
const CLASSES: usize = 4;
type Bands = [Option<BigUint>; CLASSES];

#[derive(Clone, Copy, Debug)]
pub(crate) struct ChartLimits {
    pub(crate) max_work: usize,
    pub(crate) max_color_states: usize,
    pub(crate) max_entries: usize,
}

impl Default for ChartLimits {
    fn default() -> Self {
        Self {
            max_work: 80_000_000,
            max_color_states: 196,
            max_entries: 65_536,
        }
    }
}

#[derive(Debug)]
pub(crate) struct PeelResult {
    pub(crate) support: Mask,
    pub(crate) incumbent: BigUint,
    pub(crate) cuts: Vec<ForcedCut>,
    pub(crate) cannot_improve: bool,
    pub(crate) class_lower: Bands,
    scalar: Option<Chart<1>>,
    stratified: Option<Chart<CLASSES>>,
}

#[derive(Debug)]
pub(crate) struct ForcedCut {
    pub(crate) parent: Mask,
    pub(crate) sibling: Mask,
    pub(crate) exact_cost: BigUint,
}

impl PeelResult {
    pub(crate) fn into_fallback(self, scale: &BigUint) -> Option<FallbackBounds> {
        let mut bytes = 2 * 1024 * 1024;
        let stratified = self
            .stratified
            .and_then(|chart| FallbackRegion::pack(chart, scale, &mut bytes));
        let scalar = self
            .scalar
            .and_then(|chart| FallbackRegion::pack(chart, scale, &mut bytes));
        (stratified.is_some() || scalar.is_some()).then_some(FallbackBounds { scalar, stratified })
    }

    pub(crate) fn proper_lower(&self, support: Mask, fractional_bits: usize) -> u128 {
        if support.count_ones() <= 2 {
            return 0;
        }
        let scalar = self.scalar.as_ref().and_then(|chart| chart.proper(support));
        let stratified = self
            .stratified
            .as_ref()
            .and_then(|chart| chart.proper(support));
        let Some(value) = scalar.into_iter().chain(stratified).max() else {
            return 0;
        };
        if fractional_bits <= FRACTION_BITS {
            return (value >> (FRACTION_BITS - fractional_bits))
                .to_u128()
                .unwrap_or(u128::MAX);
        }
        let shift = fractional_bits - FRACTION_BITS;
        if value.is_zero() {
            return 0;
        }
        if shift >= u128::BITS as usize {
            return u128::MAX;
        }
        (value << shift).to_u128().unwrap_or(u128::MAX)
    }

    pub(crate) fn reconstruct(&self, mut plan: JoinTree) -> JoinTree {
        for cut in self.cuts.iter().rev() {
            let first = JoinTree::Leaf(cut.sibling.trailing_zeros() as usize);
            let rest = cut.sibling & (cut.sibling - 1);
            let sibling = if rest == 0 {
                first
            } else {
                join(first, JoinTree::Leaf(rest.trailing_zeros() as usize))
            };
            plan = join(plan, sibling);
        }
        plan
    }
}

/// Cap-independent lower bounds recycled by unrestricted support search.
pub(crate) struct FallbackBounds {
    scalar: Option<FallbackRegion>,
    stratified: Option<FallbackRegion>,
}

impl FallbackBounds {
    pub(crate) fn proper(&self, support: Mask) -> Option<&BigUint> {
        let scalar = self.scalar.as_ref().and_then(|r| r.get(support));
        let stratified = self.stratified.as_ref().and_then(|r| r.get(support));
        scalar
            .into_iter()
            .chain(stratified)
            .map(|row| &row.proper)
            .filter(|proper| !proper.is_zero())
            .max()
    }

    pub(crate) fn excludes_multi(&self, support: Mask, charge: &BigUint, cap: &BigUint) -> bool {
        self.stratified
            .as_ref()
            .and_then(|r| r.get(support))
            .is_some_and(|row| {
                row.multi
                    .as_ref()
                    .is_none_or(|proper| charge + proper >= *cap)
            })
    }
}

pub(crate) fn peel_forced_cuts<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    incumbent: &BigUint,
    limits: ChartLimits,
    deadline: &SearchDeadline,
) -> Result<Option<PeelResult>, String> {
    let Some(tree) = case.factorized_tree() else {
        return Ok(None);
    };
    validate_support(&case.graph, support)?;
    let mut peel = Peeler::new(case, support, incumbent)?;
    peel.apply::<1>(None)?;
    let mut budget = Budget::new(limits, deadline);
    let baseline_support = peel.result.support;
    let baseline = Config::new(preferred_root(&case.graph, baseline_support));
    build_stratified(tree, &baseline, &mut peel, &mut budget)?;

    budget.reserve = budget.work / 4;
    let config = adapt(tree, &mut peel, &mut budget)?;
    budget.reserve = 0;
    let residual = peel.result.support;
    if let Some(mut config) = config {
        if residual & bit(config.root) == 0 {
            config.root = preferred_root(&case.graph, residual);
        }
        config
            .colors
            .iter_mut()
            .for_each(|color| *color &= residual);
        config
            .colors
            .retain(|&color| color != 0 && color != residual);
        if residual != baseline_support || config != baseline {
            build_stratified(tree, &config, &mut peel, &mut budget)?;
        }
    }
    Ok(Some(peel.result))
}

/// Covers every physical cherry matching that can beat the root-inclusive residual cap.
/// A returned matching carries a lower bound, not an assertion of feasibility.
pub(crate) fn small_matching_cover<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    peel: &PeelResult,
    cap: &BigUint,
    deadline: &SearchDeadline,
) -> Result<Option<Vec<(Vec<Mask>, BigUint)>>, String> {
    let support = peel.support;
    if support.count_ones() < 3 || case.factorized_tree().is_none() || deadline.reached_now() {
        return Ok(None);
    }
    let root = case.card(support)?.borrow().clone();
    if deadline.reached_now() {
        return Ok(None);
    }
    if &root >= cap {
        return Ok(Some(Vec::new()));
    }
    let proper_cap = cap - &root;
    let mut seeds = Vec::new();
    for a in vertices(support) {
        if deadline.reached_now() {
            return Ok(None);
        }
        for b in vertices(case.graph.adjacency[a] & support).filter(|&b| b > a) {
            let pair = bit(a) | bit(b);
            let price = case.card(pair)?.borrow().clone();
            if price < proper_cap {
                if seeds.len() == MATCHING_EDGE_LIMIT {
                    return Ok(None);
                }
                seeds.push((pair, price));
            }
        }
    }
    let (prices, candidates) = matching_candidates(&seeds, &root, cap, &peel.class_lower);
    if deadline.reached_now() {
        return Ok(None);
    }
    if candidates.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let mut budget = Budget::new(
        ChartLimits {
            max_work: MATCHING_WORK_LIMIT,
            ..ChartLimits::default()
        },
        deadline,
    );
    let mut geometry = MatchingGeometry {
        case,
        peel,
        seeds: &seeds,
        ids: BTreeMap::new(),
        rows: Vec::new(),
    };
    let Some(mut cuts) = geometry.root_cuts(support, &mut budget)? else {
        return Ok(None);
    };
    let mut survivors = Vec::new();
    for (flags, base) in candidates {
        let Some(lower) = matching_lower(
            &mut cuts,
            &geometry.rows,
            flags,
            &prices,
            &root,
            cap,
            &mut budget,
        ) else {
            return Ok(None);
        };
        if let Some(lower) = lower {
            survivors.push((flags, base.max(lower)));
        }
    }
    if (9..=32).contains(&survivors.len()) && !deadline.reached_now() {
        geometry.deepen(support, &prices, cap, &mut survivors, &budget)?;
    }
    survivors.sort_unstable_by_key(|(flags, _)| *flags);
    Ok(Some(
        survivors
            .into_iter()
            .map(|(flags, bound)| {
                let mut matching: Vec<_> = seeds
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (mask, _))| (flags & (1 << i) != 0).then_some(*mask))
                    .collect();
                matching.sort_unstable();
                (matching, bound)
            })
            .collect(),
    ))
}

fn build_stratified<O: CardinalityOracle>(
    tree: &FactorizedTreeData,
    config: &Config,
    peel: &mut Peeler<'_, O>,
    budget: &mut Budget<'_>,
) -> Result<(), String> {
    let support = peel.result.support;
    if peel.result.cannot_improve || support.count_ones() < 2 {
        return Ok(());
    }
    if let Some(chart) = Chart::<CLASSES>::build(tree, support, config, budget) {
        peel.apply_stratified(&chart, budget)?;
        peel.result.stratified = Some(chart);
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn colored_bounds<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    root: usize,
    colors: &[Mask],
    limits: ChartLimits,
    deadline: &SearchDeadline,
) -> Result<Option<Bands>, String> {
    let Some(tree) = case.factorized_tree() else {
        return Ok(None);
    };
    validate_support(&case.graph, support)?;
    if support.count_ones() < 2 || root >= tree.n || support & bit(root) == 0 {
        return Err("colored bounds require a nonsingleton support containing the root".into());
    }
    let config = Config {
        root,
        colors: colors.iter().map(|color| color & support).collect(),
    };
    let mut budget = Budget::new(limits, deadline);
    let Some(chart) = Chart::<CLASSES>::build(tree, support, &config, &mut budget) else {
        return Ok(None);
    };
    let mut screen = Screen::new(case, support)?;
    let mut bounds = chart.bounds(support, &screen.charge, &case.scale);
    if let Some(physical) = screen.refine(case, &chart, &mut budget, None)? {
        strengthen(&mut bounds, physical);
    }
    Ok(Some(bounds))
}

fn validate_support(graph: &Graph, support: Mask) -> Result<(), String> {
    if support == 0 || support & !graph.full != 0 || !graph.connected(support) {
        return Err("colored chart requires a nonempty connected support".into());
    }
    Ok(())
}

#[derive(Clone, Eq, PartialEq)]
struct Config {
    root: usize,
    colors: Vec<Mask>,
}

impl Config {
    fn new(root: usize) -> Self {
        Self {
            root,
            colors: Vec::new(),
        }
    }
}

fn adapt<O: CardinalityOracle>(
    tree: &FactorizedTreeData,
    peel: &mut Peeler<'_, O>,
    budget: &mut Budget<'_>,
) -> Result<Option<Config>, String> {
    let support = peel.result.support;
    if peel.result.cannot_improve || support.count_ones() < 2 {
        return Ok(None);
    }
    let mut best = None;
    for root in root_candidates(tree, &peel.case.graph, support) {
        let config = Config::new(root);
        if try_chart(tree, support, &config, peel, budget, &mut best)? {
            return Ok(Some(config));
        }
        if budget.out_of_work() {
            break;
        }
    }
    let Some(mut best) = best else {
        return Ok(None);
    };
    while !budget.out_of_work() {
        let mut next = None;
        for color in color_candidates(tree, support, &best.config, &best.hits) {
            let mut config = best.config.clone();
            config.colors.push(color);
            if try_chart(tree, support, &config, peel, budget, &mut next)? {
                return Ok(Some(config));
            }
            if budget.out_of_work() {
                break;
            }
        }
        let Some(next) = next else { break };
        best = next;
    }
    Ok(Some(best.config))
}

struct Choice {
    config: Config,
    proper: BigUint,
    hits: Vec<usize>,
}

fn try_chart<O: CardinalityOracle>(
    tree: &FactorizedTreeData,
    support: Mask,
    config: &Config,
    peel: &mut Peeler<'_, O>,
    budget: &mut Budget<'_>,
    best: &mut Option<Choice>,
) -> Result<bool, String> {
    let Some(chart) = Chart::<1>::build(tree, support, config, budget) else {
        return Ok(false);
    };
    peel.apply(Some(&chart))?;
    if peel.result.cannot_improve || peel.result.support != support {
        peel.result.scalar = Some(chart);
        return Ok(true);
    }
    let key = chart.projection.key(support);
    let proper = &chart.dp[config.root][support.count_ones() as usize][&key][0]
        .as_ref()
        .expect("full relaxation is inhabited")
        .proper;
    if best.as_ref().is_none_or(|old| proper > &old.proper) {
        let mut hits = vec![0; tree.n];
        chart.trace(config.root, support.count_ones() as usize, key, &mut hits);
        *best = Some(Choice {
            config: config.clone(),
            proper: proper.clone(),
            hits,
        });
        peel.result.scalar = Some(chart);
    }
    Ok(false)
}

fn root_candidates(tree: &FactorizedTreeData, graph: &Graph, support: Mask) -> Vec<usize> {
    let first = preferred_root(graph, support);
    let mut largest = vec![0; graph.n];
    centroid_sizes(graph, support, first, 0, &mut largest);
    let center = vertices(support)
        .min_by_key(|&u| largest[u])
        .expect("nonempty support");
    let pair_root = vertices(support)
        .flat_map(|u| {
            tree.adj_q[u]
                .iter()
                .filter(move |(v, _)| *v > u && support & bit(*v) != 0)
                .map(move |(v, q)| (u, *v, product(&grid(&tree.raw_bases[u]), &grid(q))))
        })
        .min_by(|a, b| (&a.2, a.0, a.1).cmp(&(&b.2, b.0, b.1)))
        .map_or(first, |(a, b, _)| {
            if (graph.adjacency[a] & support).count_ones()
                >= (graph.adjacency[b] & support).count_ones()
            {
                a
            } else {
                b
            }
        });
    let mut result = vec![first];
    for root in [center, pair_root] {
        if !result.contains(&root) {
            result.push(root);
        }
    }
    result
}

fn centroid_sizes(
    graph: &Graph,
    support: Mask,
    u: usize,
    parent: Mask,
    largest: &mut [usize],
) -> usize {
    let mut size = 1;
    let mut max_child = 0;
    for v in vertices(graph.adjacency[u] & support & !parent) {
        let child_size = centroid_sizes(graph, support, v, bit(u), largest);
        size += child_size;
        max_child = max_child.max(child_size);
    }
    largest[u] = max_child.max(support.count_ones() as usize - size);
    size
}

fn preferred_root(graph: &Graph, support: Mask) -> usize {
    vertices(support)
        .max_by_key(|&u| {
            (
                (graph.adjacency[u] & support).count_ones(),
                std::cmp::Reverse(u),
            )
        })
        .expect("nonempty validated support")
}

fn color_candidates(
    tree: &FactorizedTreeData,
    support: Mask,
    config: &Config,
    hits: &[usize],
) -> Vec<Mask> {
    let mut over: Vec<_> = vertices(support).filter(|&v| hits[v] > 1).collect();
    let mut candidates = vec![over.iter().fold(0, |mask, &v| mask | bit(v))];
    over.sort_by_key(|&v| std::cmp::Reverse(hits[v]));
    candidates.push(over.iter().take(4).fold(0, |mask, &v| mask | bit(v)));
    candidates.push(
        vertices(support & !bit(config.root))
            .filter(|&v| hits[v] == 0)
            .take(8)
            .fold(0, |mask, v| mask | bit(v)),
    );
    let mut leaves: Vec<_> = vertices(support)
        .filter_map(|leaf| {
            let mut neighbors = tree.adj_q[leaf]
                .iter()
                .filter(|(v, _)| support & bit(*v) != 0);
            let &(anchor, _) = neighbors.next()?;
            if neighbors.next().is_some() {
                return None;
            }
            let (_, factor) = tree.adj_q[anchor].iter().find(|(v, _)| *v == leaf)?;
            Some((leaf, factor))
        })
        .collect();
    leaves.sort_by(|(a, x), (b, y)| {
        (&y.numerator * &x.denominator)
            .cmp(&(&x.numerator * &y.denominator))
            .then(a.cmp(b))
    });
    let mask_of =
        |slice: &[(usize, &Rational)]| slice.iter().fold(0, |mask, &(v, _)| mask | bit(v));
    let first = 4.min(leaves.len());
    let second = 8.min(leaves.len());
    candidates.push(mask_of(&leaves[..first]));
    candidates.push(mask_of(&leaves[first..second]));
    candidates.push(mask_of(&leaves[leaves.len() - first..]));
    let mut seen = config.colors.clone();
    candidates.retain(|&color| {
        if color == 0 || color == support || seen.contains(&color) {
            return false;
        }
        seen.push(color);
        true
    });
    candidates
}

struct Peeler<'a, O> {
    case: &'a PreparedCase<O>,
    result: PeelResult,
    screen: Screen,
}

impl<'a, O: CardinalityOracle> Peeler<'a, O> {
    fn new(case: &'a PreparedCase<O>, support: Mask, incumbent: &BigUint) -> Result<Self, String> {
        let screen = Screen::new(case, support)?;
        let mut this = Self {
            case,
            screen,
            result: PeelResult {
                support,
                incumbent: incumbent.clone(),
                cuts: Vec::new(),
                cannot_improve: false,
                class_lower: std::array::from_fn(|_| None),
                scalar: None,
                stratified: None,
            },
        };
        this.reset_bounds();
        Ok(this)
    }

    fn reset_bounds(&mut self) {
        let n = self.result.support.count_ones() as usize;
        self.result.class_lower =
            std::array::from_fn(|i| (i < n / 2).then(|| self.screen.charge.clone()));
        self.result.cannot_improve = self.screen.charge >= self.result.incumbent;
    }

    fn merge_bounds(&mut self, bounds: Bands) {
        strengthen(&mut self.result.class_lower, bounds);
        self.result.cannot_improve = self
            .result
            .class_lower
            .iter()
            .flatten()
            .all(|lower| lower >= &self.result.incumbent);
    }

    fn apply_stratified(
        &mut self,
        chart: &Chart<CLASSES>,
        budget: &mut Budget<'_>,
    ) -> Result<(), String> {
        loop {
            self.apply(Some(chart))?;
            let support = self.result.support;
            if self.result.cannot_improve || support.is_power_of_two() {
                return Ok(());
            }
            self.merge_bounds(chart.bounds(support, &self.screen.charge, &self.case.scale));
            if self.result.cannot_improve || budget.out_of_work() {
                return Ok(());
            }
            if let Some(physical) =
                self.screen
                    .refine(self.case, chart, budget, Some(&self.result.incumbent))?
            {
                self.merge_bounds(physical);
            }
            self.apply::<1>(None)?;
            if self.result.support == support {
                return Ok(());
            }
        }
    }

    fn apply<const BINS: usize>(&mut self, chart: Option<&Chart<BINS>>) -> Result<(), String> {
        while !self.result.cannot_improve && self.result.support.count_ones() > 1 {
            if let Some(chart) = chart {
                let lower = chart.lower(self.result.support, &self.screen.charge, &self.case.scale);
                self.merge_bounds(std::array::from_fn(|_| Some(lower.clone())));
                if self.result.cannot_improve {
                    break;
                }
            }
            let (sibling, residual, cost) =
                match self
                    .screen
                    .evaluate(chart, &self.case.scale, &self.result.incumbent)
                {
                    Screening::Closed => {
                        self.result.cannot_improve = true;
                        break;
                    }
                    Screening::Open => break,
                    Screening::Forced {
                        sibling,
                        residual,
                        cost,
                    } => (sibling, residual, cost),
                };
            self.result.cuts.push(ForcedCut {
                parent: self.result.support,
                sibling,
                exact_cost: cost.clone(),
            });
            self.result.support = residual;
            self.result.incumbent -= cost;
            self.screen = Screen::new(self.case, residual)?;
            self.reset_bounds();
        }
        Ok(())
    }
}

fn strengthen(prior: &mut Bands, new: Bands) {
    for (old, new) in prior.iter_mut().zip(new) {
        if let Some(value) = old {
            if let Some(new) = new {
                *value = std::mem::take(value).max(new);
            } else {
                *old = None;
            }
        }
    }
}

struct Screen {
    charge: BigUint,
    cuts: Vec<[CutChild; 2]>,
}

enum Screening {
    Closed,
    Open,
    Forced {
        sibling: Mask,
        residual: Mask,
        cost: BigUint,
    },
}

struct CutChild {
    support: Mask,
    charge: BigUint,
    lower: BigUint,
}

impl Screen {
    fn new<O: CardinalityOracle>(case: &PreparedCase<O>, support: Mask) -> Result<Self, String> {
        let charge = |s: Mask| -> Result<BigUint, String> {
            if s.is_power_of_two() {
                Ok(BigUint::zero())
            } else {
                Ok(case.card(s)?.borrow().clone())
            }
        };
        let child = |s| -> Result<CutChild, String> {
            let charge = charge(s)?;
            Ok(CutChild {
                support: s,
                lower: charge.clone(),
                charge,
            })
        };
        let mut sides = Vec::new();
        collect_sides(
            &case.graph,
            support,
            bit(support.trailing_zeros() as usize),
            0,
            &mut sides,
        );
        let cuts = sides
            .into_iter()
            .map(|side| Ok([child(side)?, child(support ^ side)?]))
            .collect::<Result<_, String>>()?;
        Ok(Self {
            charge: charge(support)?,
            cuts,
        })
    }

    fn refine<O: CardinalityOracle>(
        &mut self,
        case: &PreparedCase<O>,
        chart: &Chart<CLASSES>,
        budget: &mut Budget<'_>,
        incumbent: Option<&BigUint>,
    ) -> Result<Option<Bands>, String> {
        if budget.out_of_work() {
            return Ok(None);
        }
        let mut projected = CutProjection {
            case,
            chart,
            rows: BTreeMap::new(),
        };
        let mut one_layer = empty_bands();
        for [left, right] in &mut self.cuts {
            if budget.spend(CUT_WORK).is_none()
                || !projected.ensure(left.support, Some(&left.charge), budget)?
                || !projected.ensure(right.support, Some(&right.charge), budget)?
            {
                return Ok(None);
            }
            let a = projected.bands(left.support);
            let b = projected.bands(right.support);
            left.raise_lower(a);
            right.raise_lower(b);
            convolve(&mut one_layer, a, b);
        }
        add_charge(&mut one_layer, &self.charge);
        if let Some(cap) = incumbent {
            if one_layer.iter().flatten().all(|lower| lower >= cap)
                || !matches!(self.evaluate::<1>(None, &case.scale, cap), Screening::Open)
            {
                return Ok(Some(one_layer));
            }
        }

        let edge_sides: Vec<_> = self.cuts.iter().map(|[a, _]| a.support).collect();
        let mut two_layers = empty_bands();
        for [left, right] in &mut self.cuts {
            if budget.spend(CUT_WORK).is_none() {
                return Ok(Some(one_layer));
            }
            let Some(a) = projected.refine_child(left, &edge_sides, budget)? else {
                return Ok(Some(one_layer));
            };
            let Some(b) = projected.refine_child(right, &edge_sides, budget)? else {
                return Ok(Some(one_layer));
            };
            convolve(
                &mut two_layers,
                nonleaf(left.support, &a),
                nonleaf(right.support, &b),
            );
        }
        add_charge(&mut two_layers, &self.charge);
        strengthen(&mut one_layer, two_layers);
        Ok(Some(one_layer))
    }

    fn evaluate<const BINS: usize>(
        &mut self,
        chart: Option<&Chart<BINS>>,
        scale: &BigUint,
        incumbent: &BigUint,
    ) -> Screening {
        let mut surviving = None;
        let mut count = 0;
        for pair in &mut self.cuts {
            if &pair[0].lower + &pair[1].lower + &self.charge >= *incumbent {
                continue;
            }
            if let Some(chart) = chart {
                for child in &mut *pair {
                    if child.support.count_ones() > 2 {
                        let new = chart.lower(child.support, &child.charge, scale);
                        child.lower = std::mem::take(&mut child.lower).max(new);
                    }
                }
                if &pair[0].lower + &pair[1].lower + &self.charge >= *incumbent {
                    continue;
                }
            }
            count += 1;
            surviving = Some(pair);
        }
        let Some([a, b]) = surviving else {
            return Screening::Closed;
        };
        if count != 1 {
            return Screening::Open;
        }
        let (small, large) = if a.support.count_ones() <= b.support.count_ones() {
            (a, b)
        } else {
            (b, a)
        };
        if small.support.count_ones() > 2 {
            return Screening::Open;
        }
        Screening::Forced {
            sibling: small.support,
            residual: large.support,
            cost: &self.charge + &small.charge,
        }
    }
}

// Enumerating each real root cut covers all plans. A second layer restores the
// geography of each root child; only complete sweeps can exclude a parent bin.
const CUT_WORK: usize = CLASSES * CLASSES;

struct CutProjection<'a, O> {
    case: &'a PreparedCase<O>,
    chart: &'a Chart<CLASSES>,
    rows: BTreeMap<Mask, Bands>,
}

impl<O: CardinalityOracle> CutProjection<'_, O> {
    fn ensure(
        &mut self,
        support: Mask,
        known_charge: Option<&BigUint>,
        budget: &Budget<'_>,
    ) -> Result<bool, String> {
        if support.is_power_of_two() || self.rows.contains_key(&support) {
            return Ok(true);
        }
        if self.rows.len() >= budget.limits.max_entries {
            return Ok(false);
        }
        let projected = if let Some(charge) = known_charge {
            projected_cut_bands(support, charge, &self.case.scale, Some(self.chart))
        } else {
            projected_cut_bands(
                support,
                self.case.card(support)?.borrow(),
                &self.case.scale,
                Some(self.chart),
            )
        };
        self.rows.insert(support, projected);
        Ok(true)
    }

    fn bands(&self, support: Mask) -> Option<&Bands> {
        if support.is_power_of_two() {
            None
        } else {
            Some(&self.rows[&support])
        }
    }

    fn refine_child(
        &mut self,
        child: &mut CutChild,
        edge_sides: &[Mask],
        budget: &mut Budget<'_>,
    ) -> Result<Option<Bands>, String> {
        let Some(base) = self.bands(child.support) else {
            return Ok(Some(empty_bands()));
        };
        let mut bounds = base.clone();
        if child.support.count_ones() <= 2 {
            return Ok(Some(bounds));
        }
        let mut by_cut = empty_bands();
        for [left, right] in subcuts(child.support, edge_sides) {
            if budget.spend(CUT_WORK).is_none()
                || !self.ensure(left, None, budget)?
                || !self.ensure(right, None, budget)?
            {
                return Ok(None);
            }
            convolve(&mut by_cut, self.bands(left), self.bands(right));
        }
        add_charge(&mut by_cut, &child.charge);
        strengthen(&mut bounds, by_cut);
        child.raise_lower(Some(&bounds));
        Ok(Some(bounds))
    }
}

impl CutChild {
    fn raise_lower(&mut self, bounds: Option<&Bands>) {
        if let Some(value) = bounds.and_then(|b| b.iter().flatten().min()) {
            if &self.lower < value {
                self.lower.clone_from(value);
            }
        }
    }
}

fn nonleaf(support: Mask, bounds: &Bands) -> Option<&Bands> {
    (!support.is_power_of_two()).then_some(bounds)
}

fn empty_bands() -> Bands {
    std::array::from_fn(|_| None)
}

fn add_charge(bands: &mut Bands, charge: &BigUint) {
    for value in bands.iter_mut().flatten() {
        *value += charge;
    }
}

fn convolve(out: &mut Bands, left: Option<&Bands>, right: Option<&Bands>) {
    fn take_min(slot: &mut Option<BigUint>, value: BigUint) {
        if slot.as_ref().is_none_or(|old| &value < old) {
            *slot = Some(value);
        }
    }
    match (left, right) {
        (None, None) => take_min(&mut out[0], BigUint::zero()),
        (Some(child), None) | (None, Some(child)) => {
            for (slot, cost) in out.iter_mut().zip(child) {
                if let Some(cost) = cost {
                    if slot.as_ref().is_none_or(|old| cost < old) {
                        *slot = Some(cost.clone());
                    }
                }
            }
        }
        (Some(left), Some(right)) => {
            for (i, a) in left.iter().enumerate() {
                let Some(a) = a else { continue };
                for (j, b) in right.iter().enumerate() {
                    if let Some(b) = b {
                        take_min(&mut out[(i + j + 1).min(CLASSES - 1)], a + b);
                    }
                }
            }
        }
    }
}

const MATCHING_EDGE_LIMIT: usize = 8;
const MATCHING_WORK_LIMIT: usize = 1_000_000;

fn matching_candidates(
    seeds: &[(Mask, BigUint)],
    root: &BigUint,
    cap: &BigUint,
    bounds: &Bands,
) -> (Vec<BigUint>, Vec<(usize, BigUint)>) {
    let limit = 1 << seeds.len();
    let mut unions = vec![None::<Mask>; limit];
    unions[0] = Some(0);
    let mut prices = vec![BigUint::zero(); limit];
    let mut candidates = Vec::new();
    for flags in 1usize..limit {
        let rest = flags & (flags - 1);
        let Some(union) = unions[rest] else { continue };
        let (edge, price) = &seeds[flags.trailing_zeros() as usize];
        if union & edge != 0 {
            continue;
        }
        unions[flags] = Some(union | edge);
        prices[flags] = &prices[rest] + price;
        if let Some(projected) = &bounds[cherry_bin(flags)] {
            let base = (root + &prices[flags]).max(projected.clone());
            if &base < cap {
                candidates.push((flags, base));
            }
        }
    }
    (prices, candidates)
}

fn cherry_bin(flags: usize) -> usize {
    (flags.count_ones() as usize).min(CLASSES) - 1
}

struct MatchingGeometry<'a, O> {
    case: &'a PreparedCase<O>,
    peel: &'a PeelResult,
    seeds: &'a [(Mask, BigUint)],
    ids: BTreeMap<Mask, usize>,
    rows: Vec<MatchingRow>,
}

struct MatchingRow {
    size: u32,
    inside: usize,
    crossed: usize,
    charge: BigUint,
    chart: Bands,
}

struct MatchingBranch {
    node: usize,
    cuts: Vec<[usize; 2]>,
    refined: BTreeMap<usize, Option<BigUint>>,
}

struct MatchingGrace<'a> {
    sides: Vec<Mask>,
    prices: &'a [BigUint],
    memo: BTreeMap<(Mask, usize, u8), GraceBound>,
    row_limit: usize,
    budget: Budget<'a>,
}

struct GraceBound {
    lower: BigUint,
    exact: bool,
}

impl<O: CardinalityOracle> MatchingGeometry<'_, O> {
    fn deepen(
        &mut self,
        support: Mask,
        prices: &[BigUint],
        cap: &BigUint,
        survivors: &mut Vec<(usize, BigUint)>,
        remaining: &Budget<'_>,
    ) -> Result<(), String> {
        let limits = ChartLimits {
            max_work: remaining.work.min(40_000),
            ..remaining.limits
        };
        let mut grace = MatchingGrace {
            sides: Vec::new(),
            prices,
            memo: BTreeMap::new(),
            row_limit: self.rows.len() + 4096,
            budget: Budget::new(limits, remaining.deadline),
        };
        collect_sides(
            &self.case.graph,
            support,
            bit(support.trailing_zeros() as usize),
            0,
            &mut grace.sides,
        );
        for depth in [3, 4] {
            survivors.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
            let mut next = 0;
            while next < survivors.len() && survivors.len() > 8 {
                if grace.budget.out_of_work() {
                    return Ok(());
                }
                let Some(lower) =
                    self.grace_lower(support, survivors[next].0, depth, cap, &mut grace)?
                else {
                    return Ok(());
                };
                if &lower >= cap {
                    survivors.remove(next);
                } else {
                    let old = &mut survivors[next].1;
                    if lower > *old {
                        *old = lower;
                    }
                    next += 1;
                }
            }
        }
        Ok(())
    }

    // A clipped result certifies only its threshold. An unclipped result is the
    // exact minimum of this relaxation and can also be reused at larger caps.
    fn grace_lower(
        &mut self,
        support: Mask,
        flags: usize,
        depth: u8,
        cap: &BigUint,
        grace: &mut MatchingGrace<'_>,
    ) -> Result<Option<BigUint>, String> {
        if grace.budget.spend(1).is_none() {
            return Ok(None);
        }
        let key = (support, flags, depth);
        if let Some(done) = grace.memo.get(&key) {
            if done.exact || &done.lower >= cap {
                return Ok(Some(done.lower.clone().min(cap.clone())));
            }
        }
        let Some(id) = self.grace_id(support, grace.row_limit)? else {
            return Ok(None);
        };
        let row = &self.rows[id];
        let Some(base) = row.lower(flags, grace.prices) else {
            return Ok(Some(cap.clone()));
        };
        if depth == 0 || row.size <= 2 || &base >= cap {
            return Ok(Some(base.min(cap.clone())));
        }
        let charge = row.charge.clone();
        let mut best = cap.clone();
        for i in 0..grace.sides.len() {
            if grace.budget.spend(1).is_none() {
                return Ok(None);
            }
            let left = support & grace.sides[i];
            let right = support ^ left;
            if left == 0 || right == 0 {
                continue;
            }
            let Some([a, b]) = self.split_matching(left, right, flags) else {
                continue;
            };
            let Some(lid) = self.grace_id(left, grace.row_limit)? else {
                return Ok(None);
            };
            let Some(rid) = self.grace_id(right, grace.row_limit)? else {
                return Ok(None);
            };
            let (Some(left_base), Some(right_base)) = (
                self.rows[lid].lower(a, grace.prices),
                self.rows[rid].lower(b, grace.prices),
            ) else {
                continue;
            };
            if &charge + left_base + &right_base >= best {
                continue;
            }
            let left_cap = &best - &charge - &right_base;
            let Some(l) = self.grace_lower(left, a, depth - 1, &left_cap, grace)? else {
                return Ok(None);
            };
            if l >= left_cap {
                continue;
            }
            let right_cap = &best - &charge - &l;
            let Some(r) = self.grace_lower(right, b, depth - 1, &right_cap, grace)? else {
                return Ok(None);
            };
            best = best.min(&charge + l + r);
        }
        let lower = base.max(best);
        if grace.memo.len() < 8192 {
            grace.memo.insert(
                key,
                GraceBound {
                    exact: &lower < cap,
                    lower: lower.clone(),
                },
            );
        }
        Ok(Some(lower))
    }

    fn grace_id(&mut self, support: Mask, limit: usize) -> Result<Option<usize>, String> {
        if let Some(&id) = self.ids.get(&support) {
            return Ok(Some(id));
        }
        if self.rows.len() >= limit {
            return Ok(None);
        }
        self.id(support).map(Some)
    }

    fn split_matching(&self, left: Mask, right: Mask, flags: usize) -> Option<[usize; 2]> {
        let mut a = 0;
        let mut pending = flags;
        while pending != 0 {
            let i = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let seed = self.seeds[i].0;
            let part = seed & left;
            if part == seed {
                a |= 1 << i;
            } else if part != 0 {
                return None;
            }
        }
        let b = flags ^ a;
        ((a != 0 || left.is_power_of_two()) && (b != 0 || right.is_power_of_two()))
            .then_some([a, b])
    }

    fn root_cuts(
        &mut self,
        support: Mask,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<[MatchingBranch; 2]>>, String> {
        let mut edge_sides = Vec::new();
        collect_sides(
            &self.case.graph,
            support,
            bit(support.trailing_zeros() as usize),
            0,
            &mut edge_sides,
        );
        let mut cuts = Vec::new();
        for [left, right] in subcuts(support, &edge_sides) {
            if !self.can_seed(left) || !self.can_seed(right) {
                continue;
            }
            let Some(left) = self.branch(left, &edge_sides, budget)? else {
                return Ok(None);
            };
            let Some(right) = self.branch(right, &edge_sides, budget)? else {
                return Ok(None);
            };
            cuts.push([left, right]);
        }
        Ok(Some(cuts))
    }

    fn branch(
        &mut self,
        support: Mask,
        edge_sides: &[Mask],
        budget: &mut Budget<'_>,
    ) -> Result<Option<MatchingBranch>, String> {
        let node = self.id(support)?;
        let mut cuts = Vec::new();
        if support.count_ones() > 2 {
            for [left, right] in subcuts(support, edge_sides) {
                if budget.spend(1).is_none() {
                    return Ok(None);
                }
                if !self.can_seed(left) || !self.can_seed(right) {
                    continue;
                }
                cuts.push([self.id(left)?, self.id(right)?]);
            }
        }
        Ok(Some(MatchingBranch {
            node,
            cuts,
            refined: BTreeMap::new(),
        }))
    }

    fn can_seed(&self, support: Mask) -> bool {
        support.is_power_of_two() || self.seeds.iter().any(|(edge, _)| support & edge == *edge)
    }

    fn id(&mut self, support: Mask) -> Result<usize, String> {
        if let Some(&id) = self.ids.get(&support) {
            return Ok(id);
        }
        let mut inside = 0;
        let mut crossed = 0;
        for (i, (edge, _)) in self.seeds.iter().enumerate() {
            let part = support & edge;
            if part == *edge {
                inside |= 1 << i;
            } else if part != 0 {
                crossed |= 1 << i;
            }
        }
        let size = support.count_ones();
        let (charge, mut chart) = if size == 1 {
            (BigUint::zero(), empty_bands())
        } else {
            let charge = self.case.card(support)?.borrow().clone();
            let chart = projected_cut_bands(
                support,
                &charge,
                &self.case.scale,
                self.peel.stratified.as_ref(),
            );
            (charge, chart)
        };
        if let Some(proper) = self
            .peel
            .scalar
            .as_ref()
            .and_then(|scalar| scalar.proper(support))
        {
            let lower = &charge + ((proper * &self.case.scale) >> FRACTION_BITS);
            for band in chart.iter_mut().flatten() {
                if *band < lower {
                    band.clone_from(&lower);
                }
            }
        }
        let id = self.rows.len();
        self.rows.push(MatchingRow {
            size,
            inside,
            crossed,
            charge,
            chart,
        });
        self.ids.insert(support, id);
        Ok(id)
    }
}

impl MatchingRow {
    fn lower(&self, flags: usize, prices: &[BigUint]) -> Option<BigUint> {
        if self.crossed & flags != 0 {
            return None;
        }
        if self.size == 1 {
            return Some(BigUint::zero());
        }
        let local = self.inside & flags;
        if local == 0 {
            return None;
        }
        let projected = self.chart[cherry_bin(local)].as_ref()?;
        let seeds = if self.size == 2 {
            self.charge.clone()
        } else {
            &self.charge + &prices[local]
        };
        Some(seeds.max(projected.clone()))
    }
}

fn matching_lower(
    cuts: &mut [[MatchingBranch; 2]],
    rows: &[MatchingRow],
    flags: usize,
    prices: &[BigUint],
    root: &BigUint,
    cap: &BigUint,
    budget: &mut Budget<'_>,
) -> Option<Option<BigUint>> {
    let mut best = cap.clone();
    for [left, right] in cuts {
        budget.spend(1)?;
        let (Some(a), Some(b)) = (
            rows[left.node].lower(flags, prices),
            rows[right.node].lower(flags, prices),
        ) else {
            continue;
        };
        if root + &a + &b >= best {
            continue;
        }
        let Some(a) = left.lower(rows, flags, prices, a, budget)? else {
            continue;
        };
        if root + &a + &b >= best {
            continue;
        }
        let Some(b) = right.lower(rows, flags, prices, b, budget)? else {
            continue;
        };
        best = best.min(root + a + b);
    }
    Some((&best < cap).then_some(best))
}

impl MatchingBranch {
    fn lower(
        &mut self,
        rows: &[MatchingRow],
        flags: usize,
        prices: &[BigUint],
        base: BigUint,
        budget: &mut Budget<'_>,
    ) -> Option<Option<BigUint>> {
        // A two-vertex seed is already charged, not split as a larger parent.
        if rows[self.node].size <= 2 {
            return Some(Some(base));
        }
        let local = rows[self.node].inside & flags;
        if let Some(done) = self.refined.get(&local) {
            return Some(done.clone());
        }
        let mut proper = None;
        for &[left, right] in &self.cuts {
            budget.spend(1)?;
            let (Some(a), Some(b)) = (
                rows[left].lower(local, prices),
                rows[right].lower(local, prices),
            ) else {
                continue;
            };
            let value = a + b;
            if proper.as_ref().is_none_or(|old| &value < old) {
                proper = Some(value);
            }
        }
        let result = proper.map(|sum| base.max(&rows[self.node].charge + sum));
        self.refined.insert(local, result.clone());
        Some(result)
    }
}

fn projected_cut_bands(
    support: Mask,
    charge: &BigUint,
    scale: &BigUint,
    chart: Option<&Chart<CLASSES>>,
) -> Bands {
    if let Some(chart) = chart.filter(|chart| support & !chart.projection.region == 0) {
        return chart.bounds(support, charge, scale);
    }
    let count = support.count_ones() as usize / 2;
    std::array::from_fn(|i| (i < count).then(|| charge.clone()))
}

fn subcuts(support: Mask, edge_sides: &[Mask]) -> impl Iterator<Item = [Mask; 2]> + '_ {
    edge_sides.iter().filter_map(move |side| {
        let left = support & side;
        let right = support ^ left;
        (left != 0 && right != 0).then_some([left, right])
    })
}

fn collect_sides(
    graph: &Graph,
    within: Mask,
    at: Mask,
    parent: Mask,
    sides: &mut Vec<Mask>,
) -> Mask {
    let mut below = at;
    for v in vertices(graph.adjacency[at.trailing_zeros() as usize] & within & !parent) {
        let side = collect_sides(graph, within, bit(v), at, sides);
        below |= side;
        sides.push(side);
    }
    below
}

struct Budget<'a> {
    limits: ChartLimits,
    deadline: &'a SearchDeadline,
    work: usize,
    reserve: usize,
    entries: usize,
}

impl<'a> Budget<'a> {
    fn new(limits: ChartLimits, deadline: &'a SearchDeadline) -> Self {
        Self {
            limits,
            deadline,
            work: limits.max_work,
            reserve: 0,
            entries: limits.max_entries,
        }
    }

    fn out_of_work(&self) -> bool {
        self.work <= self.reserve || self.deadline.reached_now()
    }

    fn spend(&mut self, n: usize) -> Option<()> {
        if n > self.work - self.reserve {
            self.work = self.reserve;
            return None;
        }
        let left = self.work - n;
        if (self.work >> 10 != left >> 10) && self.deadline.reached_now() {
            return None;
        }
        self.work = left;
        Some(())
    }

    fn allocate(&mut self, n: usize) -> Option<()> {
        self.entries = self.entries.checked_sub(n)?;
        Some(())
    }
}

fn grid(value: &Rational) -> BigUint {
    (&value.numerator << FRACTION_BITS) / &value.denominator
}

fn product(a: &BigUint, b: &BigUint) -> BigUint {
    (a * b) >> FRACTION_BITS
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

fn join(a: JoinTree, b: JoinTree) -> JoinTree {
    JoinTree::Join(Box::new(a), Box::new(b))
}

// Profiles enumerate feasible (size, mixed-radix color counts) but retain only
// the smallest downward-rounded raw product at each label. Operands in each
// profile merge come from disjoint geographic regions, so adding labels cannot carry.
type Profile = Vec<BTreeMap<usize, BigUint>>;
type Scores<const BINS: usize> = Vec<BTreeMap<usize, [Option<Cell>; BINS]>>;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Split {
    left_size: usize,
    left_key: usize,
    right_top: usize,
    right_size: usize,
    right_key: usize,
}

#[derive(Debug)]
struct Cell {
    proper: BigUint,
    split: Option<Split>,
}

#[derive(Debug)]
struct Chart<const BINS: usize> {
    projection: Projection,
    dp: Vec<Scores<BINS>>,
}

#[derive(Debug)]
struct Projection {
    region: Mask,
    layers: Vec<Mask>,
    colored: Mask,
    labels: Vec<usize>,
}

impl Projection {
    fn key(&self, support: Mask) -> usize {
        vertices(support & self.colored)
            .map(|v| self.labels[v])
            .sum()
    }

    fn coordinates(&self, support: Mask) -> Option<(usize, usize, usize)> {
        if support & !self.region != 0 {
            return None;
        }
        let top = self
            .layers
            .iter()
            .map(|layer| layer & support)
            .find(|&at| at != 0)?
            .trailing_zeros() as usize;
        Some((top, support.count_ones() as usize, self.key(support)))
    }
}

struct FallbackRegion {
    projection: Projection,
    tops: Box<[Box<[PackedRow]>]>,
}

type PackedRow = Box<[(usize, PackedCell)]>;

struct PackedCell {
    proper: BigUint,
    multi: Option<BigUint>,
}

impl FallbackRegion {
    fn pack<const BINS: usize>(
        chart: Chart<BINS>,
        scale: &BigUint,
        bytes: &mut usize,
    ) -> Option<Self> {
        use std::mem::size_of;
        let Chart { projection, dp } = chart;
        // Charge both index metadata and heap storage before retaining each row.
        let metadata = size_of::<Self>()
            + projection.labels.capacity() * size_of::<usize>()
            + projection.layers.capacity() * size_of::<Mask>()
            + dp.len() * size_of::<Box<[PackedRow]>>()
            + dp.iter()
                .map(|rows| rows.len() * size_of::<PackedRow>())
                .sum::<usize>();
        let mut room = bytes.checked_sub(metadata)?;
        let mut retained = false;
        let tops = dp
            .into_iter()
            .map(|rows| {
                rows.into_iter()
                    .enumerate()
                    .map(|(size, row)| {
                        if size <= 2 {
                            return Vec::new().into_boxed_slice();
                        }
                        let mut packed = Vec::new();
                        for (key, cells) in row {
                            let Some(proper) =
                                cells.iter().flatten().map(|cell| &cell.proper).min()
                            else {
                                continue;
                            };
                            let multi = cells[1..].iter().flatten().map(|cell| &cell.proper).min();
                            if proper.is_zero() && BINS == 1 {
                                continue;
                            }
                            let estimate = size_of::<(usize, PackedCell)>()
                                .saturating_add(scaled_storage(proper, scale))
                                .saturating_add(multi.map_or(0, |v| scaled_storage(v, scale)));
                            let Some(left) = room.checked_sub(estimate) else {
                                continue;
                            };
                            room = left;
                            packed.push((
                                key,
                                PackedCell {
                                    proper: (proper * scale) >> FRACTION_BITS,
                                    multi: multi.map(|v| (v * scale) >> FRACTION_BITS),
                                },
                            ));
                            retained = true;
                        }
                        packed.into_boxed_slice()
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice()
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        if !retained {
            return None;
        }
        *bytes = room;
        Some(Self { projection, tops })
    }

    fn get(&self, support: Mask) -> Option<&PackedCell> {
        let (top, size, key) = self.projection.coordinates(support)?;
        let row = self.tops[top].get(size)?;
        let index = row.binary_search_by_key(&key, |(key, _)| *key).ok()?;
        Some(&row[index].1)
    }
}

fn scaled_storage(raw: &BigUint, scale: &BigUint) -> usize {
    // The pre-shift product is the largest limb buffer. Allow a 2x capacity factor.
    let words = raw.bits().saturating_add(scale.bits()).div_ceil(64);
    usize::try_from(words)
        .unwrap_or(usize::MAX)
        .saturating_mul(16)
        .saturating_add(16)
}

impl<const BINS: usize> Chart<BINS> {
    fn build(
        tree: &FactorizedTreeData,
        support: Mask,
        config: &Config,
        budget: &mut Budget<'_>,
    ) -> Option<Self> {
        if budget.out_of_work() {
            return None;
        }
        budget.entries = budget
            .limits
            .max_entries
            .min(profile_payload_entries::<BINS>(tree, support));
        if budget.entries == 0 {
            return None;
        }
        let labels = labels(tree.n, &config.colors, budget.limits.max_color_states)?;
        let (order, children, append) = orient(tree, support, config.root);
        let mut layers = Vec::new();
        layer_masks(&children, config.root, 0, &mut layers);
        let profiles = Profiles {
            children,
            append,
            labels: &labels,
            attached: vec![Vec::new(); tree.n],
        };
        let dp = profiles.evaluate(tree, &order, budget)?;
        Some(Self {
            projection: Projection {
                region: support,
                layers,
                colored: config.colors.iter().fold(0, |mask, color| mask | color),
                labels,
            },
            dp,
        })
    }

    fn row(&self, support: Mask) -> Option<&[Option<Cell>; BINS]> {
        let (top, size, key) = self.projection.coordinates(support)?;
        self.dp[top].get(size)?.get(&key)
    }

    fn proper(&self, support: Mask) -> Option<&BigUint> {
        self.row(support)?
            .iter()
            .flatten()
            .map(|cell| &cell.proper)
            .min()
    }

    fn lower(&self, support: Mask, charge: &BigUint, scale: &BigUint) -> BigUint {
        let proper = self
            .proper(support)
            .expect("connected support inside a completed chart");
        charge + ((proper * scale) >> FRACTION_BITS)
    }

    fn bounds(&self, support: Mask, charge: &BigUint, scale: &BigUint) -> [Option<BigUint>; BINS] {
        let row = self
            .row(support)
            .expect("connected support inside a completed chart");
        std::array::from_fn(|i| {
            row[i]
                .as_ref()
                .map(|cell| charge + ((&cell.proper * scale) >> FRACTION_BITS))
        })
    }

    fn trace(&self, top: usize, size: usize, key: usize, hits: &mut [usize]) {
        if size == 1 {
            return;
        }
        let split = self.dp[top][size][&key][0]
            .as_ref()
            .and_then(|cell| cell.split)
            .expect("unconditioned nonleaf state has a split");
        hits[split.right_top] += 1;
        self.trace(top, split.left_size, split.left_key, hits);
        self.trace(split.right_top, split.right_size, split.right_key, hits);
    }
}

fn profile_payload_entries<const BINS: usize>(tree: &FactorizedTreeData, support: Mask) -> usize {
    const PAYLOAD_BYTES: usize = 20 * 1024 * 1024;
    let bits = grid_upper_bits(tree, support);
    let limbs = usize::try_from(bits.div_ceil(64)).unwrap_or(usize::MAX);
    // The bound uses the larger directed multiplier of every tree edge.
    // The factor of two allows spare capacity in each BigUint limb buffer.
    let row_bytes = limbs.saturating_mul(16).saturating_mul(BINS);
    PAYLOAD_BYTES / row_bytes
}

fn grid_upper_bits(tree: &FactorizedTreeData, support: Mask) -> u64 {
    fn positive_exponent(value: &Rational) -> u64 {
        value
            .numerator
            .bits()
            .saturating_add(1)
            .saturating_sub(value.denominator.bits())
    }
    let base = vertices(support)
        .map(|v| positive_exponent(&tree.raw_bases[v]))
        .max()
        .unwrap_or(0);
    let mut expanding = 0u64;
    for u in vertices(support) {
        for (v, q) in &tree.adj_q[u] {
            if *v <= u || support & bit(*v) == 0 {
                continue;
            }
            let reverse = tree.adj_q[*v]
                .iter()
                .find(|(w, _)| *w == u)
                .expect("symmetric factorized tree edge");
            expanding =
                expanding.saturating_add(positive_exponent(q).max(positive_exponent(&reverse.1)));
        }
    }
    let floor = tree.floor.as_ref().map_or(0, positive_exponent);
    base.saturating_add(expanding)
        .max(floor)
        .saturating_add(FRACTION_BITS as u64 + u64::from(Mask::BITS.ilog2()) + 1)
}

fn layer_masks(children: &[Vec<usize>], at: usize, depth: usize, layers: &mut Vec<Mask>) {
    if depth == layers.len() {
        layers.push(0);
    }
    layers[depth] |= bit(at);
    for &child in &children[at] {
        layer_masks(children, child, depth + 1, layers);
    }
}

fn labels(n: usize, colors: &[Mask], cap: usize) -> Option<Vec<usize>> {
    if cap == 0 {
        return None;
    }
    let mut result = vec![0; n];
    let mut place: usize = 1;
    for &color in colors {
        let next = place.checked_mul(color.count_ones() as usize + 1)?;
        if next > cap {
            return None;
        }
        for v in vertices(color) {
            result[v] += place;
        }
        place = next;
    }
    Some(result)
}

fn orient(
    tree: &FactorizedTreeData,
    support: Mask,
    root: usize,
) -> (Vec<usize>, Vec<Vec<usize>>, Vec<BigUint>) {
    let mut order = vec![root];
    let mut children = vec![Vec::new(); tree.n];
    let mut append = vec![BigUint::zero(); tree.n];
    let mut seen = bit(root);
    let mut index = 0;
    while index < order.len() {
        let u = order[index];
        for (v, q) in &tree.adj_q[u] {
            let v = *v;
            if bit(v) & support & !seen != 0 {
                seen |= bit(v);
                children[u].push(v);
                append[v] = grid(q);
            }
        }
        children[u].sort_unstable();
        order.extend(&children[u]);
        index += 1;
    }
    (order, children, append)
}

struct Profiles<'a> {
    children: Vec<Vec<usize>>,
    append: Vec<BigUint>,
    labels: &'a [usize],
    attached: Vec<Profile>,
}

struct Rule {
    left: Profile,
    right_top: usize,
}

struct Term {
    size: usize,
    key: usize,
    bin: usize,
    with_root: BigUint,
}

impl Profiles<'_> {
    fn evaluate<const BINS: usize>(
        mut self,
        tree: &FactorizedTreeData,
        order: &[usize],
        budget: &mut Budget<'_>,
    ) -> Option<Vec<Scores<BINS>>> {
        let floor = tree.floor.as_ref().map_or_else(BigUint::zero, grid);
        let mut dp: Vec<_> = (0..tree.n).map(|_| Vec::new()).collect();
        let mut terms: Vec<_> = (0..tree.n).map(|_| Vec::new()).collect();
        for &top in order.iter().rev() {
            budget.spend(1)?;
            let unit = BigUint::one() << FRACTION_BITS;
            let base = grid(&tree.raw_bases[top]);
            let key = self.labels[top];
            let body = self.optional_branches(top, &singleton(key, unit), None, budget)?;
            let mut rules = Vec::new();
            self.rules(top, &singleton(key, base.clone()), &mut rules, budget)?;
            let row = score_top(key, body.len(), &floor, &rules, &terms, budget)?;
            if top != order[0] {
                terms[top] = right_terms(&row, &body, &floor, &base, budget)?;
                self.attached[top] = body;
                for raw in self.attached[top]
                    .iter_mut()
                    .flat_map(|row| row.values_mut())
                {
                    *raw = product(raw, &self.append[top]);
                }
            }
            dp[top] = row;
        }
        Some(dp)
    }

    // The t-side contains the entire prefix path; omitting the cut branch makes
    // its optional branches geographically disjoint from the other child's profile.
    fn rules(
        &self,
        at: usize,
        prefix: &Profile,
        out: &mut Vec<Rule>,
        budget: &mut Budget<'_>,
    ) -> Option<()> {
        for &v in &self.children[at] {
            let left = self.optional_branches(at, prefix, Some(v), budget)?;
            let key = self.labels[v];
            let next = require_vertex(&left, key, &self.append[v], budget)?;
            out.push(Rule { left, right_top: v });
            self.rules(v, &next, out, budget)?;
        }
        Some(())
    }

    fn optional_branches(
        &self,
        at: usize,
        prefix: &Profile,
        omit: Option<usize>,
        budget: &mut Budget<'_>,
    ) -> Option<Profile> {
        let count = prefix.iter().map(BTreeMap::len).sum();
        budget.allocate(count)?;
        budget.spend(count)?;
        let mut result = prefix.clone();
        for &child in &self.children[at] {
            if Some(child) != omit {
                merge_optional(&mut result, &self.attached[child], budget)?;
            }
        }
        Some(result)
    }
}

fn singleton(key: usize, raw: BigUint) -> Profile {
    vec![BTreeMap::new(), BTreeMap::from([(key, raw)])]
}

fn merge_optional(out: &mut Profile, other: &Profile, budget: &mut Budget<'_>) -> Option<()> {
    let right: Vec<_> = other
        .iter()
        .enumerate()
        .flat_map(|(size, row)| row.iter().map(move |(&key, raw)| (size, key, raw)))
        .collect();
    let end = out.len();
    out.resize_with(end + other.len() - 1, BTreeMap::new);
    // Descending sizes ensure newly appended branches cannot be used a second time.
    for i in (1..end).rev() {
        let (left, dest) = out.split_at_mut(i + 1);
        for (&a, x) in &left[i] {
            budget.spend(right.len())?;
            for &(j, b, y) in &right {
                let raw = product(x, y);
                match dest[j - 1].entry(a + b) {
                    Entry::Vacant(slot) => {
                        budget.allocate(1)?;
                        slot.insert(raw);
                    }
                    Entry::Occupied(mut slot) if raw < *slot.get() => {
                        slot.insert(raw);
                    }
                    Entry::Occupied(_) => {}
                }
            }
        }
    }
    Some(())
}

fn require_vertex(
    prefix: &Profile,
    key: usize,
    append: &BigUint,
    budget: &mut Budget<'_>,
) -> Option<Profile> {
    let mut next = vec![BTreeMap::new()];
    for row in prefix {
        budget.spend(row.len())?;
        budget.allocate(row.len())?;
        next.push(
            row.iter()
                .map(|(k, raw)| (k + key, product(raw, append)))
                .collect(),
        );
    }
    Some(next)
}

fn score_top<const BINS: usize>(
    key: usize,
    size_limit: usize,
    floor: &BigUint,
    rules: &[Rule],
    terms: &[Vec<Term>],
    budget: &mut Budget<'_>,
) -> Option<Scores<BINS>> {
    let mut dp: Scores<BINS> = (0..size_limit).map(|_| BTreeMap::new()).collect();
    budget.allocate(1)?;
    dp[1].insert(
        key,
        std::array::from_fn(|i| {
            (i == 0).then(|| Cell {
                proper: BigUint::zero(),
                split: None,
            })
        }),
    );
    for i in 1..size_limit - 1 {
        let (left_dp, dest) = dp.split_at_mut(i + 1);
        for rule in rules {
            let Some(left) = rule.left.get(i) else {
                continue;
            };
            let right = &terms[rule.right_top];
            for (&left_key, raw) in left {
                for (left_bin, left_cell) in left_dp[i][&left_key].iter().enumerate() {
                    let Some(cell) = left_cell else { continue };
                    budget.spend(right.len())?;
                    let left_bound = if i == 1 {
                        cell.proper.clone()
                    } else {
                        &cell.proper + raw.max(floor)
                    };
                    for term in right {
                        // A nonsingleton plan has one more cherry than bushy junctions.
                        let bin = (left_bin + term.bin + usize::from(i > 1 && term.size > 1))
                            .min(BINS - 1);
                        let row = &mut dest[term.size - 1];
                        let result = match row.entry(left_key + term.key) {
                            Entry::Vacant(slot) => {
                                budget.allocate(1)?;
                                slot.insert(std::array::from_fn(|_| None))
                            }
                            Entry::Occupied(slot) => slot.into_mut(),
                        };
                        let proper = &left_bound + &term.with_root;
                        let split = Some(Split {
                            left_size: i,
                            left_key,
                            right_top: rule.right_top,
                            right_size: term.size,
                            right_key: term.key,
                        });
                        if result[bin]
                            .as_ref()
                            .is_none_or(|old| (&proper, split) < (&old.proper, old.split))
                        {
                            result[bin] = Some(Cell { proper, split });
                        }
                    }
                }
            }
        }
    }
    Some(dp)
}

fn right_terms<const BINS: usize>(
    dp: &Scores<BINS>,
    body: &Profile,
    floor: &BigUint,
    base: &BigUint,
    budget: &mut Budget<'_>,
) -> Option<Vec<Term>> {
    let mut out = Vec::new();
    for (size, row) in body.iter().enumerate() {
        for (&key, raw) in row {
            let charge = if size == 1 {
                BigUint::zero()
            } else {
                product(raw, base).max(floor.clone())
            };
            for (bin, cell) in dp[size][&key].iter().enumerate() {
                if let Some(cell) = cell {
                    budget.allocate(1)?;
                    out.push(Term {
                        size,
                        key,
                        bin,
                        with_root: &cell.proper + &charge,
                    });
                }
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::super::cardinality::FactorizedOracle;
    use super::super::model::{validate_plan, PreparedInput};
    use super::*;
    use crate::input::InputCase;
    use std::time::Instant;

    #[test]
    fn unique_cuts_reconstruct_in_reverse_order() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["10", "10", "10", "10"],
            &["1/100", "100", "1/100"],
            None,
        );
        let cap = &case.scale * 105u32;
        let peel = peel_forced_cuts(
            &case,
            case.graph.full,
            &cap,
            ChartLimits::default(),
            &deadline(),
        )
        .unwrap()
        .unwrap();
        assert!(!peel.cannot_improve);
        assert_eq!(peel.cuts.len(), 2);
        let cut = &peel.cuts[0];
        assert_eq!(cut.parent, case.graph.full);
        assert_eq!(cut.sibling.count_ones(), 2);
        assert_eq!(cut.exact_cost, &case.scale * 101u32);
        assert_eq!(peel.cuts[1].parent, cut.parent ^ cut.sibling);
        assert_eq!(peel.cuts[1].exact_cost, case.scale);
        assert_eq!(peel.incumbent, &case.scale * 3u32);
        let plan = peel.reconstruct(JoinTree::Leaf(peel.support.trailing_zeros() as usize));
        assert_eq!(
            validate_plan(&case, &plan).unwrap().scaled_cost,
            &case.scale * 102u32
        );
    }

    #[test]
    fn overlapping_colors_floor_and_zero_factor_are_conservative() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["2", "3", "5", "7"],
            &["0", "1/16", "1/16"],
            Some("2"),
        );
        for root in 0..4 {
            let bins = colored_bounds(
                &case,
                case.graph.full,
                root,
                &[0b0101, 0b1100],
                ChartLimits::default(),
                &deadline(),
            )
            .unwrap()
            .unwrap();
            assert_eq!(
                bins,
                [
                    Some(&case.scale * 6u32),
                    Some(&case.scale * 99u32 / 16u32),
                    None,
                    None
                ]
            );
        }
    }

    #[test]
    fn exhausted_chart_does_not_discard_exact_cut_screening() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3]],
            &["10", "10", "10", "10"],
            &["1/100", "100", "1/100"],
            None,
        );
        let limits = ChartLimits {
            max_work: 0,
            ..ChartLimits::default()
        };
        let cap = &case.scale * 105u32;
        let peel = peel_forced_cuts(&case, case.graph.full, &cap, limits, &deadline())
            .unwrap()
            .unwrap();
        assert!(!peel.cannot_improve);
        assert_eq!(peel.cuts.len(), 2);
        assert_eq!(peel.incumbent, &case.scale * 3u32);
        assert_eq!(peel.proper_lower(case.graph.full, 8), 0);
        assert!(
            colored_bounds(&case, case.graph.full, 0, &[], limits, &deadline())
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn completed_classes_survive_exhaustion_after_baseline() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]],
            &["2"; 6],
            &["1"; 5],
            None,
        );
        let within = case.graph.full;
        let config = Config::new(preferred_root(&case.graph, within));
        let stop = deadline();
        let defaults = ChartLimits::default();
        let mut budget = Budget::new(defaults, &stop);
        let chart = Chart::<CLASSES>::build(
            case.factorized_tree().unwrap(),
            within,
            &config,
            &mut budget,
        )
        .unwrap();
        let expected = chart.bounds(within, &case.card(within).unwrap(), &case.scale);
        let limits = ChartLimits {
            max_work: defaults.max_work - budget.work,
            ..defaults
        };
        let cap = &case.scale * 256u32;
        let peel = peel_forced_cuts(&case, within, &cap, limits, &stop)
            .unwrap()
            .unwrap();
        assert!(peel.cuts.is_empty());
        assert!(!peel.cannot_improve);
        assert!(peel.scalar.is_none() && peel.stratified.is_some());
        assert_eq!(peel.class_lower, expected);
    }

    #[test]
    fn deeper_matching_bound_reuses_only_valid_cap_thresholds() {
        let edges: Vec<_> = (1..=7).map(|v| [v - 1, v]).collect();
        let case = fixture(&edges, &["1"; 8], &["1"; 7], None);
        let support = case.graph.full;
        let wide = &case.scale * 8u32;
        let peel = Peeler::new(&case, support, &wide).unwrap().result;
        let seeds = [(0b11, case.scale.clone())];
        let prices = [BigUint::zero(), case.scale.clone()];
        let stop = deadline();
        let mut geometry = MatchingGeometry {
            case: &case,
            peel: &peel,
            seeds: &seeds,
            ids: BTreeMap::new(),
            rows: Vec::new(),
        };
        let mut grace = MatchingGrace {
            sides: Vec::new(),
            prices: &prices,
            memo: BTreeMap::new(),
            row_limit: 64,
            budget: Budget::new(ChartLimits::default(), &stop),
        };
        collect_sides(&case.graph, support, 1, 0, &mut grace.sides);
        let clipped = &case.scale * 4u32;
        let five = &case.scale * 5u32;
        let six = &case.scale * 6u32;
        assert_eq!(
            geometry
                .grace_lower(support, 1, 3, &clipped, &mut grace)
                .unwrap(),
            Some(clipped.clone())
        );
        assert!(!grace.memo[&(support, 1, 3)].exact);
        assert_eq!(
            geometry
                .grace_lower(support, 1, 3, &wide, &mut grace)
                .unwrap(),
            Some(five.clone())
        );
        assert!(grace.memo[&(support, 1, 3)].exact);
        assert_eq!(
            geometry
                .grace_lower(support, 1, 3, &clipped, &mut grace)
                .unwrap(),
            Some(clipped)
        );
        assert_eq!(
            geometry
                .grace_lower(support, 1, 4, &wide, &mut grace)
                .unwrap(),
            Some(six)
        );
        grace.budget.work = 0;
        assert!(geometry
            .grace_lower(support, 1, 3, &wide, &mut grace)
            .unwrap()
            .is_none());
        assert_eq!(grace.memo[&(support, 1, 3)].lower, five);
    }

    #[test]
    fn small_matching_cover_retains_every_strictly_improving_matching() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [2, 4], [4, 5]],
            &["1", "2", "4", "6", "1", "3"],
            &["3/4", "1/2", "5/4", "5/4", "1/2"],
            None,
        );
        let support = case.graph.full;
        let stop = deadline();
        let wide = &case.scale * 1000u32;
        let projected = peel_forced_cuts(&case, support, &wide, ChartLimits::default(), &stop)
            .unwrap()
            .unwrap();
        let bare = Peeler::new(&case, support, &wide).unwrap().result;
        let exact = exact_matchings(&case, support, &mut BTreeMap::new());
        let optimum = exact.values().min().unwrap();
        assert!(exact.len() > 5);
        for peel in [bare, projected] {
            assert_eq!(peel.support, support);
            for cap in [optimum.clone(), optimum + 1u32, &case.scale * 99u32] {
                let cover: BTreeMap<_, _> = small_matching_cover(&case, &peel, &cap, &stop)
                    .unwrap()
                    .unwrap()
                    .into_iter()
                    .collect();
                assert!(cover.values().all(|lower| lower < &cap));
                for (matching, exact_cost) in &exact {
                    if exact_cost < &cap {
                        assert!(cover.contains_key(matching), "lost {matching:?}");
                    }
                    if let Some(lower) = cover.get(matching) {
                        assert!(lower <= exact_cost);
                    }
                }
            }
        }
    }

    #[test]
    fn matching_cover_declines_if_nine_edges_are_affordable() {
        let edges: Vec<_> = (1..=9).map(|v| [v - 1, v]).collect();
        let case = fixture(&edges, &["1"; 10], &["1"; 9], None);
        let cap = &case.scale * 100u32;
        let peel = Peeler::new(&case, case.graph.full, &cap).unwrap().result;
        assert!(small_matching_cover(&case, &peel, &cap, &deadline())
            .unwrap()
            .is_none());
    }

    fn exact_matchings(
        case: &PreparedCase<FactorizedOracle>,
        support: Mask,
        memo: &mut BTreeMap<Mask, BTreeMap<Vec<Mask>, BigUint>>,
    ) -> BTreeMap<Vec<Mask>, BigUint> {
        if let Some(saved) = memo.get(&support) {
            return saved.clone();
        }
        if support.is_power_of_two() {
            return BTreeMap::from([(Vec::new(), BigUint::zero())]);
        }
        let charge = case.card(support).unwrap();
        if support.count_ones() == 2 {
            return BTreeMap::from([(vec![support], charge)]);
        }
        let mut result = BTreeMap::<Vec<Mask>, BigUint>::new();
        let anchor = bit(support.trailing_zeros() as usize);
        let mut left = (support - 1) & support;
        while left != 0 {
            let right = support ^ left;
            if left & anchor != 0 && case.graph.connected(left) && case.graph.connected(right) {
                for (a, x) in exact_matchings(case, left, memo) {
                    for (b, y) in exact_matchings(case, right, memo) {
                        let mut matching: Vec<_> = a.iter().copied().chain(b).collect();
                        matching.sort_unstable();
                        let value = &charge + &x + y;
                        result
                            .entry(matching)
                            .and_modify(|old| {
                                if value < *old {
                                    old.clone_from(&value);
                                }
                            })
                            .or_insert(value);
                    }
                }
            }
            left = (left - 1) & support;
        }
        memo.insert(support, result.clone());
        result
    }

    #[test]
    fn second_physical_layer_recovers_three_cherry_geography() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [2, 4], [4, 5]],
            &["1", "2", "4", "6", "1", "3"],
            &["3/4", "1/2", "5/4", "5/4", "1/2"],
            None,
        );
        let support = case.graph.full;
        let scale = &case.scale;
        let stop = deadline();
        let limits = ChartLimits::default();
        let chart = Chart::<CLASSES>::build(
            case.factorized_tree().unwrap(),
            support,
            &Config::new(0),
            &mut Budget::new(limits, &stop),
        )
        .unwrap();
        let mut screen = Screen::new(&case, support).unwrap();
        let projected = chart.bounds(support, &screen.charge, scale);
        assert_eq!(projected[2], Some(scale * 1163u32 / 16u32));

        let one_layer = ChartLimits {
            max_work: CUT_WORK * screen.cuts.len(),
            ..limits
        };
        let first = screen
            .refine(&case, &chart, &mut Budget::new(one_layer, &stop), None)
            .unwrap()
            .unwrap();
        assert_eq!(first, projected);

        let full = screen
            .refine(&case, &chart, &mut Budget::new(limits, &stop), None)
            .unwrap()
            .unwrap();
        assert_eq!(
            full,
            [
                Some(scale * 897u32 / 16u32),
                Some(scale * 861u32 / 16u32),
                Some(scale * 1563u32 / 16u32),
                None
            ]
        );
    }

    #[test]
    fn fallback_prescales_admissible_proper_and_multi_bounds() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [3, 4]],
            &["2"; 5],
            &["1/3"; 4],
            None,
        );
        let support = 0b1111;
        let scale = &case.scale;
        let chart = Chart::<CLASSES>::build(
            case.factorized_tree().unwrap(),
            support,
            &Config::new(0),
            &mut Budget::new(ChartLimits::default(), &deadline()),
        )
        .unwrap();
        let charge = case.card(support).unwrap();
        let projected = chart.bounds(support, &charge, scale);
        let fallback = PeelResult {
            support,
            incumbent: BigUint::ZERO,
            cuts: Vec::new(),
            cannot_improve: false,
            class_lower: empty_bands(),
            scalar: None,
            stratified: Some(chart),
        }
        .into_fallback(scale)
        .unwrap();

        for mask in [0b0111, 0b1110, 0b1111] {
            let exact = if mask == support {
                scale * 20u32 / 9u32
            } else {
                scale * 4u32 / 3u32
            };
            let lower = fallback.proper(mask).unwrap();
            assert!(!lower.is_zero() && lower <= &exact);
        }
        assert!(fallback.proper(case.graph.full).is_none());
        assert!(!fallback.excludes_multi(case.graph.full, &charge, &BigUint::ZERO));
        let threshold = projected[1].as_ref().unwrap();
        assert!(fallback.excludes_multi(support, &charge, threshold));
        assert!(!fallback.excludes_multi(support, &charge, &(threshold + 1u32)));
        assert!(threshold <= &(&charge + scale * 8u32 / 3u32));
        assert!(fallback.excludes_multi(0b0111, &case.card(0b0111).unwrap(), &(scale * 100u32)));
    }

    #[test]
    fn fixed_grid_conversion_downwards_and_words_at_the_boundary() {
        let n = Mask::BITS as usize;
        let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let case = fixture(&edges, &vec!["1"; n], &vec!["1/3"; n - 1], None);
        let support = bit(n - 1) | bit(n - 2) | bit(n - 3);
        let limits = ChartLimits::default();
        let chart = Chart::<1>::build(
            case.factorized_tree().unwrap(),
            support,
            &Config::new(n - 1),
            &mut Budget::new(limits, &deadline()),
        )
        .unwrap();
        let result = PeelResult {
            support,
            incumbent: BigUint::zero(),
            cuts: Vec::new(),
            cannot_improve: false,
            class_lower: std::array::from_fn(|_| None),
            scalar: Some(chart),
            stratified: None,
        };
        assert_eq!(result.proper_lower(support, 8), 85);
        assert_eq!(result.proper_lower(support, 512), u128::MAX);
        assert_eq!(result.proper_lower(bit(0), 8), 0);
    }

    fn deadline() -> SearchDeadline {
        SearchDeadline::new(Instant::now(), None)
    }

    fn fixture(
        edges: &[[usize; 2]],
        bases: &[&str],
        factors: &[&str],
        floor: Option<&str>,
    ) -> PreparedCase<FactorizedOracle> {
        let input = InputCase {
            name: "rooted-colored-chart".to_owned(),
            n: bases.len(),
            m: edges.len(),
            edges: edges.to_vec(),
            base_cards: Some(bases.iter().map(|x| (*x).to_owned()).collect()),
            edge_selectivities: Some(factors.iter().map(|x| (*x).to_owned()).collect()),
            card_floor: floor.map(str::to_owned),
            ..InputCase::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!("factorized fixture")
        };
        case
    }
}

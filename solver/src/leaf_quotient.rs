//! Bounded pendant-inventory charts on an induced support of a factorized tree.
//! Core vertices retain their identities. An eligible pendant is represented by its count;
//! mixed inventories use the smallest available append factors at each node independently.

#[path = "leaf_marks.rs"]
mod leaf_marks;

use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::model::{JoinTree, Mask, PreparedCase, Rational, SearchDeadline};
use super::quotient_product::QuotientProduct;
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{hash_map::Entry, HashMap};
use std::mem::size_of;

const VERTICES: usize = Mask::BITS as usize;
const COUNT_SLOTS: usize = VERTICES + 1;
const CLASS_SLOTS: usize = 5;
const LABEL_BITS: u32 = 10;
const LABEL_MASK: u64 = (1 << LABEL_BITS) - 1;
const GRID_BITS: u32 = 52;
const GRID_LIMIT: u64 = 1 << (64 - LABEL_BITS);
const POLL_INTERVAL: usize = 4096;
const INSIDE_BYTES: usize = 30 << 20;
const DEAD_ROW: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    pub(crate) max_rows: usize,
    pub(crate) max_labels: usize,
    pub(crate) max_seed_labels: usize,
    pub(crate) max_work: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_rows: 300_000,
            max_labels: 8_000_000,
            max_seed_labels: 250_000,
            max_work: 200_000_000,
        }
    }
}

pub(crate) enum ExactQuotient {
    Optimum { cost: BigUint, plan: JoinTree },
    NoImprovement,
}

pub(crate) struct SeedBounds {
    pub(crate) root_lower: BigUint,
    pub(crate) seeds: Vec<SeedBound>,
    pub(crate) strategy: SeedStrategy,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SeedStrategy {
    Direct,
    SmallEdgeCover,
}

#[derive(Clone, Copy)]
enum SeedPolicy {
    Keep,
    SmallCover,
}

pub(crate) struct SeedBound {
    pub(crate) cherries: Vec<Mask>,
    pub(crate) lower: BigUint,
}

pub(crate) struct CherryBounds {
    /// Root-inclusive bounds for 0, 1, 2, 3, and at least 4 cherries, clipped at U.
    pub(crate) by_count: [BigUint; CLASS_SLOTS],
}

pub(crate) struct BushyBounds {
    pub(crate) root_lower: BigUint,
    pub(crate) at_least_two: BigUint,
}

/// A complete exact replay includes ties at U; `None` is not a certificate.
pub(crate) fn exact<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
) -> Result<Option<ExactQuotient>, String> {
    let Some(layout) = Layout::new(case, support, Projection::Homogeneous) else {
        return Ok(None);
    };
    if deadline.reached_now() {
        return Ok(None);
    }
    let root_cost = exact_charge(case, support)?;
    if root_cost > *incumbent {
        return finish(deadline, Ok(ExactQuotient::NoImprovement));
    }
    let result = (|| {
        let proper = incumbent - &root_cost;
        // Reserve room above an inclusive U for the entire replay rounding window.
        let grid = Grid::new(&proper, &case.scale, u64::from(support.count_ones()) + 1)?;
        let mut chart = Chart::<1>::new(&layout, grid, deadline, limits);
        let Some(top) = chart.build(layout.core)? else {
            return Ok(ExactQuotient::NoImprovement);
        };
        let root = State::new(top, layout.leaves.len());
        if chart.inside(root) == grid.cap {
            return Ok(ExactQuotient::NoImprovement);
        }
        let mut replay = Replay {
            chart: &mut chart,
            case,
            entries: HashMap::new(),
            bytes: 0,
        };
        let cost = replay.solve(root)? + root_cost;
        if cost > *incumbent {
            return Ok(ExactQuotient::NoImprovement);
        }
        let plan = replay.materialize(root)?;
        if plan.support != support || plan.cost != cost {
            return Err(Halt::Error(
                "leaf quotient replay did not reproduce its plan cost and support".into(),
            ));
        }
        Ok(ExactQuotient::Optimum {
            cost,
            plan: plan.plan,
        })
    })();
    finish(deadline, result)
}

#[cfg(test)]
/// Every plan strictly below U has its physical cherry matching in the result.
pub(crate) fn seed_bounds<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
) -> Result<Option<SeedBounds>, String> {
    mixed::<_, _, 1>(
        case,
        support,
        pinned,
        incumbent,
        deadline,
        limits,
        |chart, top, root_cost| {
            collect_seeds(chart, top, root_cost, incumbent, case, SeedPolicy::Keep)
        },
    )
}

pub(crate) fn cherry_bounds<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
) -> Result<Option<CherryBounds>, String> {
    mixed::<_, _, CLASS_SLOTS>(
        case,
        support,
        pinned,
        incumbent,
        deadline,
        limits,
        |chart, top, root_cost| {
            Ok(CherryBounds {
                by_count: std::array::from_fn(|class| {
                    chart.bound(top, class, root_cost, incumbent, &case.scale)
                }),
            })
        },
    )
}

pub(crate) fn bushy_bounds<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
) -> Result<Option<BushyBounds>, String> {
    mixed::<_, _, 2>(
        case,
        support,
        pinned,
        incumbent,
        deadline,
        limits,
        |chart, top, root_cost| {
            let linear = chart.bound(top, 0, root_cost, incumbent, &case.scale);
            let at_least_two = chart.bound(top, 1, root_cost, incumbent, &case.scale);
            Ok(BushyBounds {
                root_lower: linear.min(at_least_two.clone()),
                at_least_two,
            })
        },
    )
}

/// Keeps one completed inside table available to both strict seed replay and physical replay.
pub(crate) fn with_proper_lower<O: CardinalityOracle, T>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
    use_inside: impl FnOnce(&mut MixedInventory<'_, '_, '_, O>) -> Result<T, String>,
) -> Result<Option<T>, String> {
    let Some(layout) = Layout::new(case, support, Projection::Mixed { pinned }) else {
        return Ok(None);
    };
    if deadline.reached_now() {
        return Ok(None);
    }
    let root_cost = exact_charge(case, support)?;
    let Some((mut chart, top)) = finish(
        deadline,
        mixed_chart::<1>(&layout, &root_cost, incumbent, case, deadline, limits),
    )?
    else {
        return Ok(None);
    };
    let mut inventory = MixedInventory {
        chart: &mut chart,
        top,
        root_cost,
        incumbent,
        case,
    };
    use_inside(&mut inventory).map(Some)
}

pub(crate) struct MixedInventory<'c, 'a, 'd, O> {
    chart: &'c mut Chart<'a, 'd, 1>,
    top: Option<State>,
    root_cost: BigUint,
    incumbent: &'c BigUint,
    case: &'a PreparedCase<O>,
}

impl<O: CardinalityOracle> MixedInventory<'_, '_, '_, O> {
    /// Proper cost only for a connected physical support. Unvisited projections report zero.
    pub(crate) fn proper_at(&self, support: Mask, fraction_bits: usize) -> u128 {
        self.chart.proper_at(support, fraction_bits)
    }

    pub(crate) fn seed_cover(&mut self) -> Result<Option<SeedBounds>, String> {
        self.replay_seeds(SeedPolicy::SmallCover)
    }

    pub(crate) fn seed_bounds(&mut self) -> Result<Option<SeedBounds>, String> {
        self.replay_seeds(SeedPolicy::Keep)
    }

    fn replay_seeds(&mut self, policy: SeedPolicy) -> Result<Option<SeedBounds>, String> {
        let deadline = self.chart.budget.deadline;
        if deadline.reached_now() {
            return Ok(None);
        }
        let result = collect_seeds(
            self.chart,
            self.top,
            &self.root_cost,
            self.incumbent,
            self.case,
            policy,
        );
        match result {
            // The cover was complete before the optional packed replay began.
            Ok(bounds) if bounds.strategy == SeedStrategy::SmallEdgeCover => Ok(Some(bounds)),
            other => finish(deadline, other),
        }
    }
}

/// A chart conditional on one physical cherry matching for this support.
pub(crate) fn with_fixed_inventory<O: CardinalityOracle, T>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    seeds: &[Mask],
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
    use_inside: impl FnOnce(&FixedInventory<'_, '_, '_>) -> Result<T, String>,
) -> Result<Option<T>, String> {
    if deadline.reached_now() || eligible_tree(case, support).is_none() {
        return Ok(None);
    }
    let mut endpoints = 0;
    for &seed in seeds {
        if seed.count_ones() != 2
            || seed & !support != 0
            || seed & endpoints != 0
            || !case.graph.connected(seed)
        {
            return Err("fixed leaf quotient requires a disjoint matching of support edges".into());
        }
        endpoints |= seed;
    }
    let Some(mut layout) = Layout::new(
        case,
        support,
        Projection::Mixed {
            pinned: pinned | endpoints,
        },
    ) else {
        return Ok(None);
    };
    layout.seeds = Some(FixedSeeds {
        pairs: seeds.into(),
        endpoints,
        split_edges: seeds
            .iter()
            .fold(0, |edges, &seed| edges | layout.child_edge(seed)),
    });
    let root_cost = exact_charge(case, support)?;
    let Some((mut chart, top)) = finish(
        deadline,
        mixed_chart::<1>(&layout, &root_cost, incumbent, case, deadline, limits),
    )?
    else {
        return Ok(None);
    };
    let root_lower = chart.bound(top, 0, &root_cost, incumbent, &case.scale);
    let (coverage, outside_ns) = match top.filter(|_| root_lower < *incumbent) {
        None => (Coverage::Closed, 0),
        Some(root) => {
            let start = std::time::Instant::now();
            let index_bytes =
                chart.rows.len() * (size_of::<Option<Box<[u64]>>>() + size_of::<Mask>());
            let available = (32usize << 20).saturating_sub(chart.table_bytes() + index_bytes);
            let cap_labels = limits.max_seed_labels.min(available / size_of::<u64>());
            let coverage = match chart.outside(root, cap_labels, 1) {
                Ok(outside) if !deadline.reached_now() => Coverage::Complete(outside),
                Ok(_) | Err(Halt::Exhausted) => Coverage::Unavailable,
                Err(Halt::Error(message)) => return Err(message),
            };
            (coverage, start.elapsed().as_nanos())
        }
    };
    use_inside(&FixedInventory {
        root_lower,
        chart: &chart,
        coverage,
        outside_ns,
    })
    .map(Some)
}

pub(crate) struct FixedInventory<'c, 'a, 'd> {
    pub(crate) root_lower: BigUint,
    chart: &'c Chart<'a, 'd, 1>,
    coverage: Coverage,
    outside_ns: u128,
}

enum Coverage {
    Closed,
    Complete(Outside),
    Unavailable,
}

impl FixedInventory<'_, '_, '_> {
    pub(crate) fn proper_at(&self, support: Mask, fraction_bits: usize) -> u128 {
        self.chart.proper_at(support, fraction_bits)
    }

    /// False excludes this operand only for the prescribed matching and original strict cap.
    pub(crate) fn eligible(&self, support: Mask) -> bool {
        let layout = self.chart.layout;
        if support == 0 || support & !layout.support != 0 {
            return false;
        }
        let outside = match &self.coverage {
            Coverage::Closed => return false,
            Coverage::Unavailable => return true,
            Coverage::Complete(outside) => outside,
        };
        let core = support & layout.core;
        if core == 0 {
            // A collapsed pendant singleton has no core label of its own.
            return support.is_power_of_two();
        }
        let count = (support & layout.leaf_mask).count_ones() as usize;
        self.chart
            .supports(core)
            .and_then(|row| outside.rows[row].as_ref())
            .and_then(|row| row.get(count))
            .is_some_and(|&cap| cap > 0)
    }

    /// One-seed operand of an affordable bushy join, not an arbitrary linear prefix.
    pub(crate) fn pure_operand(&self, support: Mask) -> bool {
        let layout = self.chart.layout;
        if support.count_ones() < 2 || support & !layout.support != 0 {
            return false;
        }
        let outside = match &self.coverage {
            Coverage::Closed => return false,
            Coverage::Unavailable => return true,
            Coverage::Complete(outside) => outside,
        };
        let core = support & layout.core;
        let count = (support & layout.leaf_mask).count_ones();
        self.chart
            .supports(core)
            .is_some_and(|row| outside.is_pure(row, count))
    }

    pub(crate) fn outside_complete(&self) -> bool {
        !matches!(self.coverage, Coverage::Unavailable)
    }

    /// Number of projected labels reached with a positive strict outside cap.
    pub(crate) fn outside_labels(&self) -> usize {
        match &self.coverage {
            Coverage::Complete(outside) => outside.reached,
            _ => 0,
        }
    }

    pub(crate) fn outside_ns(&self) -> u128 {
        self.outside_ns
    }

    pub(crate) fn pure_labels(&self) -> usize {
        match &self.coverage {
            Coverage::Complete(outside) => outside.pure_labels,
            _ => 0,
        }
    }

    /// Complete H3 lowest-junction cover with one uniquely lifted operand per feasible arc.
    pub(crate) fn lowest_operands(&self) -> Option<&[Mask]> {
        match &self.coverage {
            Coverage::Closed
                if self
                    .chart
                    .layout
                    .seeds
                    .as_ref()
                    .is_some_and(|seeds| seeds.pairs.len() == 3) =>
            {
                Some(&[])
            }
            Coverage::Complete(outside) => outside.lowest.as_deref(),
            _ => None,
        }
    }
}

pub(crate) fn eligible_core<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
    homogeneous: bool,
    pinned: Mask,
) -> Option<Mask> {
    let mode = if homogeneous {
        Projection::Homogeneous
    } else {
        Projection::Mixed { pinned }
    };
    Layout::new(case, support, mode).map(|layout| layout.core)
}

pub(crate) fn smallest_contracting_pendant<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
) -> Option<Mask> {
    let tree = eligible_tree(case, support)?;
    let p = pendants(tree, support, 0).into_iter().next()?;
    (p.q.numerator < p.q.denominator).then_some(1 << p.vertex)
}

fn mixed<O: CardinalityOracle, T, const BINS: usize>(
    case: &PreparedCase<O>,
    support: Mask,
    pinned: Mask,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
    limits: Limits,
    complete: impl FnOnce(&mut Chart<'_, '_, BINS>, Option<State>, &BigUint) -> Attempt<T>,
) -> Result<Option<T>, String> {
    let Some(layout) = Layout::new(case, support, Projection::Mixed { pinned }) else {
        return Ok(None);
    };
    if deadline.reached_now() {
        return Ok(None);
    }
    let root_cost = exact_charge(case, support)?;
    let result = (|| {
        let (mut chart, top) =
            mixed_chart::<BINS>(&layout, &root_cost, incumbent, case, deadline, limits)?;
        complete(&mut chart, top, &root_cost)
    })();
    finish(deadline, result)
}

fn mixed_chart<'a, 'd, const BINS: usize>(
    layout: &'a Layout<'a>,
    root_cost: &BigUint,
    incumbent: &BigUint,
    case: &PreparedCase<impl CardinalityOracle>,
    deadline: &'d SearchDeadline,
    limits: Limits,
) -> Attempt<(Chart<'a, 'd, BINS>, Option<State>)> {
    let proper = if incumbent > root_cost {
        incumbent - root_cost
    } else {
        BigUint::zero()
    };
    let grid = Grid::new(&proper, &case.scale, 0)?;
    let mut chart = Chart::<BINS>::new(layout, grid, deadline, limits);
    let top = if grid.cap == 0 {
        None
    } else {
        chart.cheap = chart.cheap_cherries(case)?;
        chart
            .build(layout.core)?
            .map(|row| State::new(row, layout.leaves.len()))
    };
    Ok((chart, top))
}

fn collect_seeds<O: CardinalityOracle>(
    chart: &mut Chart<'_, '_, 1>,
    top: Option<State>,
    root_cost: &BigUint,
    incumbent: &BigUint,
    case: &PreparedCase<O>,
    policy: SeedPolicy,
) -> Attempt<SeedBounds> {
    let root_lower = chart.bound(top, 0, root_cost, incumbent, &case.scale);
    let (seeds, strategy) = match top.filter(|_| root_lower < *incumbent) {
        Some(root) => chart.seed_matchings(case, root, root_cost, incumbent, policy)?,
        None => (Vec::new(), SeedStrategy::Direct),
    };
    Ok(SeedBounds {
        root_lower,
        seeds,
        strategy,
    })
}

type Attempt<T> = Result<T, Halt>;

#[derive(Debug)]
enum Halt {
    Exhausted,
    Error(String),
}

fn finish<T>(deadline: &SearchDeadline, result: Attempt<T>) -> Result<Option<T>, String> {
    match result {
        Ok(value) if !deadline.reached_now() => Ok(Some(value)),
        Ok(_) | Err(Halt::Exhausted) => Ok(None),
        Err(Halt::Error(message)) => Err(message),
    }
}

struct Budget<'a> {
    limits: Limits,
    deadline: &'a SearchDeadline,
    rows: usize,
    labels: usize,
    work: usize,
    until_poll: usize,
}

impl Budget<'_> {
    fn row(&mut self, width: usize) -> Attempt<()> {
        debit(&mut self.rows, 1, self.limits.max_rows)?;
        debit(&mut self.labels, width, self.limits.max_labels)?;
        self.step(width)
    }

    #[inline]
    fn step(&mut self, units: usize) -> Attempt<()> {
        debit(&mut self.work, units, self.limits.max_work)?;
        if units >= self.until_poll {
            if self.deadline.reached_now() {
                return Err(Halt::Exhausted);
            }
            self.until_poll = POLL_INTERVAL;
        } else {
            self.until_poll -= units;
        }
        Ok(())
    }
}

#[inline]
fn debit(counter: &mut usize, amount: usize, limit: usize) -> Attempt<()> {
    if amount > limit - *counter {
        return Err(Halt::Exhausted);
    }
    *counter += amount;
    Ok(())
}

#[derive(Clone, Copy)]
struct Grid {
    exponent: i32,
    cap: u64,
}

impl Grid {
    fn new(proper: &BigUint, scale: &BigUint, slack: u64) -> Attempt<Self> {
        let exponent = if proper.is_zero() {
            40
        } else {
            (i128::from(GRID_BITS) + i128::from(scale.bits()) - i128::from(proper.bits()))
                .clamp(-4096, 4096) as i32
        };
        let cap = Self::scaled_parts(exponent, proper, scale, |n, d| n.div_ceil(d))
            .to_u64()
            .and_then(|cap| cap.checked_add(slack))
            .filter(|&cap| cap < GRID_LIMIT)
            .ok_or(Halt::Exhausted)?;
        Ok(Self { exponent, cap })
    }

    fn down(self, raw: &Rational) -> u64 {
        self.down_scaled(&raw.numerator, &raw.denominator)
    }

    fn down_scaled(self, value: &BigUint, scale: &BigUint) -> u64 {
        Self::scaled_parts(self.exponent, value, scale, |n, d| n / d)
            .to_u64()
            .unwrap_or(self.cap)
            .min(self.cap)
    }

    fn scaled_parts(
        exponent: i32,
        numerator: &BigUint,
        denominator: &BigUint,
        divide: impl FnOnce(&BigUint, &BigUint) -> BigUint,
    ) -> BigUint {
        if exponent >= 0 {
            divide(&(numerator << exponent as usize), denominator)
        } else {
            divide(
                numerator,
                &(denominator << exponent.unsigned_abs() as usize),
            )
        }
    }

    fn to_grid(self, value: u64, fraction_bits: usize) -> u128 {
        let shift = fraction_bits as i128 - i128::from(self.exponent);
        if value == 0 || shift <= -i128::from(u64::BITS) {
            0
        } else if shift < 0 {
            u128::from(value >> (-shift as usize))
        } else if shift >= i128::from(u128::BITS) {
            u128::MAX
        } else {
            u128::from(value).saturating_mul(1 << shift as usize)
        }
    }

    fn lower_scaled(self, grid_cost: u64, scale: &BigUint) -> BigUint {
        let scaled = BigUint::from(grid_cost) * scale;
        if self.exponent <= 0 {
            scaled << self.exponent.unsigned_abs() as usize
        } else {
            // True plan costs are integers in the case scale.
            scaled.div_ceil(&(BigUint::one() << self.exponent as usize))
        }
    }
}

#[derive(Clone, Copy)]
enum Projection {
    Homogeneous,
    Mixed { pinned: Mask },
}

#[derive(Clone, Copy)]
struct Pendant<'a> {
    vertex: usize,
    anchor: Mask,
    q: &'a Rational,
}

struct FixedSeeds {
    pairs: Box<[Mask]>,
    endpoints: Mask,
    split_edges: Mask,
}

impl FixedSeeds {
    fn allows_cut(&self, edge_child: Mask, left: Mask, right: Mask) -> bool {
        // In a tree an adjacent seed pair can cross only its own cut. Its endpoints
        // may meet across that cut only as two singletons; otherwise each
        // nonsingleton child must retain a seed.
        if self.split_edges & edge_child != 0 {
            left.is_power_of_two() && right.is_power_of_two()
        } else {
            (left.is_power_of_two() || left & self.endpoints != 0)
                && (right.is_power_of_two() || right & self.endpoints != 0)
        }
    }
}

struct Layout<'a> {
    tree: &'a FactorizedTreeData,
    support: Mask,
    core: Mask,
    leaves: Vec<Pendant<'a>>,
    leaf_mask: Mask,
    seeds: Option<FixedSeeds>,
    parent: [Mask; VERTICES],
    below: [Mask; VERTICES],
    q: [Option<&'a Rational>; VERTICES],
}

impl<'a> Layout<'a> {
    fn new<O: CardinalityOracle>(
        case: &'a PreparedCase<O>,
        support: Mask,
        mode: Projection,
    ) -> Option<Self> {
        let tree = eligible_tree(case, support)?;
        let mut leaves = match mode {
            Projection::Homogeneous => pendants(tree, support, 0),
            Projection::Mixed { pinned } => {
                if pinned & !support != 0 {
                    return None;
                }
                pendants(tree, support, pinned)
            }
        };
        if matches!(mode, Projection::Homogeneous) {
            let mut start = 0;
            let mut largest = 0..0;
            while start < leaves.len() {
                let end = start + leaves[start..].partition_point(|p| p.q == leaves[start].q);
                if end - start > largest.len() {
                    largest = start..end;
                }
                start = end;
            }
            if largest.len() < 2 {
                return None;
            }
            leaves = leaves[largest].to_vec();
        }
        let leaf_mask = leaves.iter().fold(0, |mask, p| mask | (1 << p.vertex));
        let core = support ^ leaf_mask;
        let mut layout = Self {
            tree,
            support,
            core,
            leaves,
            leaf_mask,
            seeds: None,
            parent: [0; VERTICES],
            below: [0; VERTICES],
            q: [None; VERTICES],
        };
        layout.orient(core.trailing_zeros() as usize, 0);
        Some(layout)
    }

    fn width(&self, core: Mask) -> usize {
        if let Some(seeds) = &self.seeds {
            // A designated endpoint can occur alone before its cherry, but once
            // merged its entire physical seed must occur in every ancestor.
            if core.is_power_of_two() {
                return 1;
            }
            let mut has_seed = false;
            for &seed in &seeds.pairs {
                let overlap = core & seed;
                if overlap == seed {
                    has_seed = true;
                } else if overlap != 0 {
                    return 0;
                }
            }
            if !has_seed {
                return 0;
            }
        }
        1 + self.leaves.iter().filter(|p| p.anchor & core != 0).count()
    }

    fn orient(&mut self, vertex: usize, parent: Mask) -> Mask {
        let bit = 1 << vertex;
        let mut below = bit;
        self.parent[vertex] = parent;
        for (next, q) in &self.tree.adj_q[vertex] {
            let next_bit = 1 << *next;
            if next_bit & self.support != 0 && next_bit != parent {
                self.q[*next] = Some(q);
                below |= self.orient(*next, bit);
            }
        }
        self.below[vertex] = below;
        below
    }

    fn child_edge(&self, cherry: Mask) -> Mask {
        let first = cherry.trailing_zeros() as usize;
        if self.parent[first] & cherry != 0 {
            1 << first
        } else {
            cherry ^ (1 << first)
        }
    }
}

fn eligible_tree<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
) -> Option<&FactorizedTreeData> {
    let tree = case.factorized_tree()?;
    (support != 0 && support & !case.graph.full == 0 && case.graph.connected(support))
        .then_some(tree)
}

fn pendants(tree: &FactorizedTreeData, support: Mask, pinned: Mask) -> Vec<Pendant<'_>> {
    if support.count_ones() < 3 {
        return Vec::new();
    }
    let mut leaves = Vec::new();
    for vertex in vertices(support & !pinned) {
        let mut neighbors = tree.adj_q[vertex]
            .iter()
            .filter(|(w, _)| support & (1 << *w) != 0);
        let Some((anchor, _)) = neighbors.next() else {
            continue;
        };
        if neighbors.next().is_none() {
            let (_, q) = tree.adj_q[*anchor]
                .iter()
                .find(|(w, _)| *w == vertex)
                .expect("pendant edge has a reverse tree arc");
            leaves.push(Pendant {
                vertex,
                anchor: 1 << *anchor,
                q,
            });
        }
    }
    leaves.sort_unstable_by(|a, b| cmp_rational(a.q, b.q).then(a.vertex.cmp(&b.vertex)));
    leaves
}

fn cmp_rational(a: &Rational, b: &Rational) -> Ordering {
    (&a.numerator * &b.denominator).cmp(&(&b.numerator * &a.denominator))
}

fn vertices(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let vertex = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(vertex)
    })
}

fn exact_charge<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    support: Mask,
) -> Result<BigUint, String> {
    if support.count_ones() == 1 {
        Ok(BigUint::zero())
    } else {
        Ok(case.card(support)?.borrow().clone())
    }
}

struct Cuts {
    core: Mask,
    rest: Mask,
}

impl Cuts {
    fn new(core: Mask) -> Self {
        Self { core, rest: core }
    }

    fn next(&mut self, layout: &Layout<'_>) -> Option<(Mask, Mask)> {
        while self.rest != 0 {
            let vertex = self.rest.trailing_zeros() as usize;
            self.rest &= self.rest - 1;
            if layout.parent[vertex] & self.core != 0 {
                let left = self.core & layout.below[vertex];
                let right = self.core ^ left;
                if layout
                    .seeds
                    .as_ref()
                    .is_none_or(|seeds| seeds.allows_cut(1 << vertex, left, right))
                {
                    return Some((left, right));
                }
            }
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct State {
    row: usize,
    count: usize,
}

impl State {
    fn new(row: usize, count: usize) -> Self {
        Self { row, count }
    }
}

struct Row {
    core: Mask,
    offset: u32,
    width: u8,
}

struct CheapCherries {
    core_edges: Vec<Mask>,
    hidden_anchors: Mask,
}

impl CheapCherries {
    fn count_limits(&self, core: Mask) -> (usize, usize) {
        let hidden = core & self.hidden_anchors != 0;
        if core.is_power_of_two() {
            (0, if hidden { COUNT_SLOTS } else { 1 })
        } else if self.core_edges.iter().any(|&edge| core & edge == edge) {
            (0, COUNT_SLOTS)
        } else if hidden {
            (1, COUNT_SLOTS)
        } else {
            (0, 0)
        }
    }
}

struct Chart<'a, 'd, const BINS: usize> {
    layout: &'a Layout<'a>,
    grid: Grid,
    floor: u64,
    product: QuotientProduct<'a>,
    cheap: Option<CheapCherries>,
    budget: Budget<'d>,
    index: HashMap<Mask, u32>,
    rows: Vec<Row>,
    entries: Vec<u64>,
}

impl<'a, 'd, const BINS: usize> Chart<'a, 'd, BINS> {
    fn new(
        layout: &'a Layout<'a>,
        grid: Grid,
        deadline: &'d SearchDeadline,
        limits: Limits,
    ) -> Self {
        let floor = layout
            .tree
            .floor
            .as_ref()
            .map_or(0, |floor| grid.down(floor));
        Self {
            layout,
            grid,
            floor,
            product: QuotientProduct::new(
                layout.core,
                &layout.tree.raw_bases,
                &layout.parent,
                &layout.q,
            ),
            cheap: None,
            budget: Budget {
                limits,
                deadline,
                rows: 0,
                labels: 0,
                work: 0,
                until_poll: 0,
            },
            index: HashMap::new(),
            rows: Vec::new(),
            entries: Vec::new(),
        }
    }

    fn build(&mut self, core: Mask) -> Attempt<Option<usize>> {
        if let Some(&known) = self.index.get(&core) {
            return Ok(row_id(known));
        }
        let (first_count, width_limit) = self
            .cheap
            .as_ref()
            .map_or((0, COUNT_SLOTS), |guard| guard.count_limits(core));
        let width = if width_limit == 0 {
            0
        } else {
            self.layout.width(core).min(width_limit)
        };
        self.budget.row(width * BINS)?;
        self.budget.step(core.count_ones() as usize)?;
        if width == 0 {
            return self.remember(core, width, &[]);
        }
        let mut charges = [0; COUNT_SLOTS];
        self.charges(core, &mut charges[..width]);
        if charges[..width].iter().all(|&x| x == self.grid.cap) {
            return self.remember(core, width, &[]);
        }

        let cap = self.grid.cap;
        let mut scratch = [[cap; BINS]; COUNT_SLOTS];
        let best = scratch.as_flattened_mut();
        if core.count_ones() == 1 {
            best[0] = 0;
        }
        let mut cuts = Cuts::new(core);
        while let Some((left, right)) = cuts.next(self.layout) {
            self.budget.step(1)?;
            let Some(l) = self.build(left)? else {
                continue;
            };
            let Some(r) = self.build(right)? else {
                continue;
            };
            self.relax_cut(best, l, r)?;
        }

        // Each live row slot is a packed (grid cost, count/class) pair. Unlike the
        // table, this scratch row is dense so singleton appends need no lookup.
        for (count, &charge) in charges[..width].iter().enumerate() {
            let slot = count * BINS;
            if count < first_count {
                best[slot..slot + BINS].fill(cap);
                continue;
            }
            if count != 0 {
                for class in 0..BINS {
                    let parent = slot
                        + if BINS == CLASS_SLOTS {
                            class.max(1)
                        } else {
                            class
                        };
                    best[parent] = best[parent].min(best[slot - BINS + class]);
                }
            }
            for class in 0..BINS {
                best[slot + class] = (best[slot + class] + charge).min(cap);
            }
        }
        self.remember(core, width, &best[..width * BINS])
    }

    fn cheap_cherries<O: CardinalityOracle>(
        &self,
        case: &PreparedCase<O>,
    ) -> Attempt<Option<CheapCherries>> {
        const SPARSE_EDGE_LIMIT: u32 = 16;
        if self.layout.seeds.is_some() || self.layout.support.count_ones() <= 2 {
            return Ok(None);
        }
        let prices = self.grid_cherry_prices(case)?;
        let affordable = vertices(self.layout.support)
            .filter(|&v| self.layout.parent[v] != 0 && prices[v] < self.grid.cap)
            .fold(0, |edges: Mask, v| edges | (1 << v));
        let edges = affordable.count_ones();
        if edges > SPARSE_EDGE_LIMIT || edges + 1 == self.layout.support.count_ones() {
            return Ok(None);
        }
        // Every nontrivial projected derivation has a core-edge cherry or a pendant
        // cherry whose cheapest available q is realized by a physical pendant. Use
        // the actual rounded edge charge, not the unrounded strict incumbent test:
        // a rejected cherry must saturate numerically even before adding anything.
        let core_edges = vertices(affordable & self.layout.core)
            .map(|v| self.layout.parent[v] | (1 << v))
            .collect();
        let hidden_anchors = vertices(affordable & self.layout.leaf_mask)
            .fold(0, |anchors, v| anchors | self.layout.parent[v]);
        Ok(Some(CheapCherries {
            core_edges,
            hidden_anchors,
        }))
    }

    fn grid_cherry_prices<O: CardinalityOracle>(
        &self,
        case: &PreparedCase<O>,
    ) -> Attempt<[u64; VERTICES]> {
        let mut edge_costs = [0; VERTICES];
        for vertex in vertices(self.layout.support) {
            let parent = self.layout.parent[vertex];
            if parent == 0 {
                continue;
            }
            let cherry = parent | (1 << vertex);
            if cherry != self.layout.support {
                let value = exact_charge(case, cherry).map_err(Halt::Error)?;
                edge_costs[vertex] = self.grid.down_scaled(&value, &case.scale);
            }
        }
        Ok(edge_costs)
    }

    fn relax_cut(&mut self, best: &mut [u64], left: usize, right: usize) -> Attempt<()> {
        let l = self.range(left);
        let r = self.range(right);
        self.budget.step(l.len() * r.len())?;
        let l_single = self.rows[left].core.count_ones() == 1;
        let r_single = self.rows[right].core.count_ones() == 1;
        for &x in &self.entries[l] {
            let (ls, lv) = unpack(x);
            for &y in &self.entries[r.clone()] {
                let (rs, rv) = unpack(y);
                let slot = match BINS {
                    1 => ls + rs,
                    2 => {
                        let branch =
                            usize::from(!(l_single && ls < BINS) && !(r_single && rs < BINS));
                        (ls & !1) + (rs & !1) + ((ls | rs | branch) & 1)
                    }
                    CLASS_SLOTS => {
                        let class = (ls % BINS + rs % BINS).clamp(1, BINS - 1);
                        (ls / BINS + rs / BINS) * BINS + class
                    }
                    _ => unreachable!("unsupported leaf chart strata"),
                };
                best[slot] = best[slot].min(lv + rv);
            }
        }
        Ok(())
    }

    fn remember(&mut self, core: Mask, width: usize, costs: &[u64]) -> Attempt<Option<usize>> {
        let cap = self.grid.cap;
        let live = costs.iter().filter(|&&value| value < cap).count();
        self.reserve(live)?;
        let id = if live == 0 {
            DEAD_ROW
        } else {
            let row = u32::try_from(self.rows.len()).map_err(|_| Halt::Exhausted)?;
            let offset = u32::try_from(self.entries.len()).map_err(|_| Halt::Exhausted)?;
            self.rows.push(Row {
                core,
                offset,
                width: width as u8,
            });
            self.entries
                .extend(costs.iter().enumerate().filter_map(|(slot, &cost)| {
                    (cost < cap).then_some((cost << LABEL_BITS) | slot as u64)
                }));
            row
        };
        self.index.insert(core, id);
        Ok(row_id(id))
    }

    fn reserve(&mut self, live: usize) -> Attempt<()> {
        let add_index = self.index.len() == self.index.capacity();
        let add_row = live != 0 && self.rows.len() == self.rows.capacity();
        let add_entries = self.entries.len() + live > self.entries.capacity();
        if !add_index && !add_row && !add_entries {
            return Ok(());
        }
        let index = if add_index {
            self.index.capacity().saturating_mul(2).saturating_add(3)
        } else {
            self.index.capacity()
        };
        let rows = if add_row {
            self.rows.capacity().max(16) * 2
        } else {
            self.rows.capacity()
        };
        let entries = if add_entries {
            (self.entries.capacity().max(128) * 2).max(self.entries.len() + live)
        } else {
            self.entries.capacity()
        };
        // Reserve by predicted post-growth capacity, not by the number of unrounded labels.
        let bytes = (index * 8 / 7 + 16) * (size_of::<(Mask, u32)>() + 1)
            + rows * size_of::<Row>()
            + entries * size_of::<u64>();
        if bytes > INSIDE_BYTES {
            return Err(Halt::Exhausted);
        }
        if add_index {
            self.index.try_reserve(1).map_err(|_| Halt::Exhausted)?;
        }
        if add_row {
            self.rows
                .try_reserve_exact(rows - self.rows.len())
                .map_err(|_| Halt::Exhausted)?;
        }
        if add_entries {
            self.entries
                .try_reserve_exact(entries - self.entries.len())
                .map_err(|_| Halt::Exhausted)?;
        }
        Ok(())
    }

    fn charges(&self, core: Mask, out: &mut [u64]) {
        let eligible = self
            .layout
            .leaves
            .iter()
            .filter(|p| p.anchor & core != 0)
            .take(out.len() - 1)
            .map(|p| p.vertex);
        self.product.charges(
            core,
            eligible,
            self.grid.exponent,
            self.grid.cap,
            self.floor,
            out,
        );
        if core == self.layout.core && self.layout.leaves.len() < out.len() {
            out[self.layout.leaves.len()] = 0;
        }
    }

    fn table_bytes(&self) -> usize {
        (self.index.capacity() * 8 / 7 + 16) * (size_of::<(Mask, u32)>() + 1)
            + self.rows.capacity() * size_of::<Row>()
            + self.entries.capacity() * size_of::<u64>()
    }

    fn range(&self, row: usize) -> std::ops::Range<usize> {
        let start = self.rows[row].offset as usize;
        let end = self
            .rows
            .get(row + 1)
            .map_or(self.entries.len(), |r| r.offset as usize);
        start..end
    }

    fn supports(&self, core: Mask) -> Option<usize> {
        self.index.get(&core).copied().and_then(row_id)
    }

    fn value(&self, row: usize, slot: usize) -> u64 {
        let entries = &self.entries[self.range(row)];
        if entries.len() == usize::from(self.rows[row].width) * BINS {
            return entries
                .get(slot)
                .map_or(self.grid.cap, |&packed| unpack(packed).1);
        }
        match entries.binary_search_by_key(&slot, |&packed| unpack(packed).0) {
            Ok(i) => unpack(entries[i]).1,
            Err(_) => self.grid.cap,
        }
    }

    fn bound(
        &self,
        top: Option<State>,
        class: usize,
        root_cost: &BigUint,
        incumbent: &BigUint,
        scale: &BigUint,
    ) -> BigUint {
        let Some(top) = top else {
            return incumbent.clone();
        };
        let value = self.value(top.row, top.count * BINS + class);
        (root_cost + self.grid.lower_scaled(value, scale)).min(incumbent.clone())
    }
}

fn row_id(row: u32) -> Option<usize> {
    (row != DEAD_ROW).then_some(row as usize)
}

#[inline]
fn unpack(packed: u64) -> (usize, u64) {
    ((packed & LABEL_MASK) as usize, packed >> LABEL_BITS)
}

impl Chart<'_, '_, 1> {
    fn inside(&self, state: State) -> u64 {
        self.value(state.row, state.count)
    }

    fn proper_at(&self, support: Mask, fraction_bits: usize) -> u128 {
        let chart = self;
        let layout = chart.layout;
        if support.count_ones() <= 2 || support & !layout.support != 0 {
            return 0;
        }
        let core = support & layout.core;
        let count = (support & layout.leaf_mask).count_ones() as usize;
        let Some(&known) = chart.index.get(&core) else {
            return 0;
        };
        let lower =
            row_id(known).map_or(chart.grid.cap, |row| chart.inside(State::new(row, count)));
        let charge = if support == layout.support {
            0
        } else {
            let eligible = layout
                .leaves
                .iter()
                .filter(|p| p.anchor & core != 0)
                .take(count)
                .map(|p| p.vertex);
            let mut charges = [0; COUNT_SLOTS];
            chart.product.charges(
                core,
                eligible,
                chart.grid.exponent,
                chart.grid.cap,
                chart.floor,
                &mut charges[..=count],
            );
            charges[count]
        };
        // Root charges are shared by all derivations of a projected label. Deduct
        // the same rounded relaxed charge the inside recurrence charged, not C(support).
        chart.grid.to_grid(lower - charge, fraction_bits)
    }

    fn seed_matchings<O: CardinalityOracle>(
        &mut self,
        case: &PreparedCase<O>,
        root: State,
        root_cost: &BigUint,
        incumbent: &BigUint,
        policy: SeedPolicy,
    ) -> Attempt<(Vec<SeedBound>, SeedStrategy)> {
        // Allow for the outside cell, a marked-map header, and hash-table slack.
        let outside_index = self.rows.len() * size_of::<Option<Box<[u64]>>>();
        let available = (32usize << 20).saturating_sub(self.table_bytes() + outside_index);
        let per_entry = size_of::<u64>() + size_of::<SeedRow>() + 3 * size_of::<(Mask, u64)>();
        let max_entries = self
            .budget
            .limits
            .max_seed_labels
            .min(available / per_entry);
        let mut outside = self.outside(root, max_entries, 2)?;
        let edge_costs = self.grid_cherry_prices(case)?;

        if outside.labels >= 8 * 1024 && matches!(policy, SeedPolicy::SmallCover) {
            if let Some((eligible_edges, cover)) =
                self.small_edge_cover(case, &outside, &edge_costs, root_cost, incumbent)?
            {
                if !cover.is_empty() {
                    if let Some(seeds) = leaf_marks::replay(
                        self,
                        &outside,
                        root,
                        eligible_edges,
                        &edge_costs,
                        root_cost,
                        incumbent,
                        &case.scale,
                    )? {
                        if !self.budget.deadline.reached_now() {
                            return Ok((seeds, SeedStrategy::Direct));
                        }
                    }
                }
                return Ok((cover, SeedStrategy::SmallEdgeCover));
            }
        }

        let mut stored = 0;
        let mut marked: HashMap<usize, Vec<SeedRow>> = HashMap::new();
        for row in 0..=root.row {
            let Some(caps) = outside.rows[row].take() else {
                continue;
            };
            let core = self.rows[row].core;
            let mut cells: Vec<SeedRow> = (0..caps.len()).map(|_| SeedRow::new()).collect();
            let mut charges = [0; COUNT_SLOTS];
            self.charges(core, &mut charges[..caps.len()]);
            for (count, &cap) in caps.iter().enumerate() {
                if cap == 0 {
                    continue;
                }
                self.budget.step(1)?;
                let state = State::new(row, count);
                let size = core.count_ones() as usize + count;
                if size == 1 {
                    store_seed(&mut cells[count], 0, 0, &mut stored, max_entries)?;
                } else if size == 2 {
                    self.mark_cherries(
                        &mut cells[count],
                        state,
                        cap,
                        &edge_costs,
                        &mut stored,
                        max_entries,
                    )?;
                } else {
                    let charge = charges[count];
                    let (earlier, dst) = cells.split_at_mut(count);
                    let dst = &mut dst[0];
                    let mut arcs = ArcChoices::new(self, state);
                    while let Some(arc) = arcs.next(self)? {
                        if let Some(right) = arc.right {
                            let Some(left_seeds) =
                                marked.get(&arc.left.row).map(|r| &r[arc.left.count])
                            else {
                                continue;
                            };
                            let Some(right_seeds) = marked.get(&right.row).map(|r| &r[right.count])
                            else {
                                continue;
                            };
                            self.budget
                                .step(left_seeds.len().saturating_mul(right_seeds.len()))?;
                            for (&left_mask, &left_cost) in left_seeds {
                                if left_cost + charge >= cap {
                                    continue;
                                }
                                for (&right_mask, &right_cost) in right_seeds {
                                    let cost = left_cost + right_cost + charge;
                                    if cost < cap {
                                        debug_assert_eq!(left_mask & right_mask, 0);
                                        store_seed(
                                            dst,
                                            left_mask | right_mask,
                                            cost,
                                            &mut stored,
                                            max_entries,
                                        )?;
                                    }
                                }
                            }
                        } else {
                            self.budget.step(earlier[arc.left.count].len())?;
                            for (&mask, &cost) in &earlier[arc.left.count] {
                                if cost + charge < cap {
                                    store_seed(dst, mask, cost + charge, &mut stored, max_entries)?;
                                }
                            }
                        }
                    }
                }
            }
            if row == root.row {
                drop(marked);
                drop(outside);
                let mut seeds = Vec::new();
                let mut bytes = 0;
                for (&mask, &cost) in &cells[root.count] {
                    self.budget.step(1)?;
                    let lower = root_cost + self.grid.lower_scaled(cost, &case.scale);
                    if lower < *incumbent {
                        let cost_bytes = usize::try_from(lower.bits().div_ceil(8))
                            .map_err(|_| Halt::Exhausted)?;
                        let witness_bytes = mask.count_ones() as usize * size_of::<Mask>();
                        let entry_bytes =
                            cost_bytes.saturating_add(witness_bytes + 2 * size_of::<SeedBound>());
                        debit(&mut bytes, entry_bytes, 8 << 20)?;
                        let mut cherries: Vec<_> = vertices(mask)
                            .map(|v| self.layout.parent[v] | (1 << v))
                            .collect();
                        cherries.sort_unstable();
                        seeds.push(SeedBound { cherries, lower });
                    }
                }
                seeds.sort_unstable_by(|a, b| a.cherries.cmp(&b.cherries));
                return Ok((seeds, SeedStrategy::Direct));
            }
            if cells.iter().any(|cell| !cell.is_empty()) {
                marked.insert(row, cells);
            }
        }
        Err(Halt::Error(
            "leaf quotient seed replay lost the root outside threshold".into(),
        ))
    }

    fn outside(&mut self, root: State, limit: usize, terminal_size: usize) -> Attempt<Outside> {
        if self.width(root.row) > limit {
            return Err(Halt::Exhausted);
        }
        let seed_endpoints = self.layout.seeds.as_ref().map(|seeds| seeds.endpoints);
        let mut outside = Outside {
            rows: vec![None; self.rows.len()],
            labels: 0,
            reached: 0,
            pure: seed_endpoints.map(|_| vec![0; self.rows.len()]),
            pure_labels: 0,
            lowest: self
                .layout
                .seeds
                .as_ref()
                .filter(|seeds| seeds.pairs.len() == 3)
                .map(|_| Vec::new()),
        };
        outside.raise(root, self.width(root.row), self.grid.cap, limit)?;
        // Children were built before parents; singleton appends stay in the same row.
        for row in (0..=root.row).rev() {
            let Some(mut up) = outside.rows[row].take() else {
                continue;
            };
            let core = self.rows[row].core;
            let mut charges = [0; COUNT_SLOTS];
            self.charges(core, &mut charges[..up.len()]);
            for count in (0..up.len()).rev() {
                let state = State::new(row, count);
                let cap = up[count];
                if cap == 0 {
                    continue;
                }
                outside.reached += 1;
                if core.count_ones() as usize + count <= terminal_size {
                    continue;
                }
                debug_assert!(self.inside(state) < cap);
                let rest = cap - charges[count];
                let mut arcs = ArcChoices::new(self, state);
                while let Some(arc) = arcs.next(self)? {
                    let l = self.inside(arc.left);
                    if let Some(right) = arc.right {
                        let r = self.inside(right);
                        if l + r < rest {
                            if let Some(endpoints) = seed_endpoints {
                                // All seed endpoints are physical core vertices. For a live
                                // child, two endpoints therefore mean exactly one whole seed.
                                let left_ends =
                                    (self.rows[arc.left.row].core & endpoints).count_ones();
                                let right_ends =
                                    (self.rows[right.row].core & endpoints).count_ones();
                                if left_ends == 2 && right_ends >= 2 {
                                    outside.mark_pure(arc.left);
                                }
                                if right_ends == 2 && left_ends >= 2 {
                                    outside.mark_pure(right);
                                }
                                if left_ends == 2 && right_ends == 2 && outside.lowest.is_some() {
                                    outside.record_lowest(
                                        self.unique_lift(arc.left),
                                        self.unique_lift(right),
                                    );
                                }
                            }
                            outside.raise(arc.left, self.width(arc.left.row), rest - r, limit)?;
                            outside.raise(right, self.width(right.row), rest - l, limit)?;
                        }
                    } else if l < rest {
                        up[arc.left.count] = up[arc.left.count].max(rest);
                    }
                }
            }
            outside.rows[row] = Some(up);
        }
        if let Some(operands) = &mut outside.lowest {
            operands.sort_unstable();
        }
        Ok(outside)
    }

    fn unique_lift(&self, state: State) -> Option<Mask> {
        let core = self.rows[state.row].core;
        if state.count == 0 {
            return Some(core);
        }
        let available = self
            .layout
            .leaves
            .iter()
            .filter(|p| p.anchor & core != 0)
            .fold(0, |mask: Mask, p| mask | (1 << p.vertex));
        (state.count == available.count_ones() as usize).then_some(core | available)
    }

    fn small_edge_cover<O: CardinalityOracle>(
        &mut self,
        case: &PreparedCase<O>,
        outside: &Outside,
        edge_costs: &[u64; VERTICES],
        root_cost: &BigUint,
        incumbent: &BigUint,
    ) -> Attempt<Option<(Mask, Vec<SeedBound>)>> {
        const EDGE_LIMIT: u32 = 5;
        if self.layout.support.is_power_of_two() {
            return Ok(None);
        }
        let mut edges = 0;
        for (row, caps) in outside.rows.iter().enumerate() {
            let Some(caps) = caps else {
                continue;
            };
            self.budget.step(1)?;
            let core = self.rows[row].core;
            let Some(count) = 2usize.checked_sub(core.count_ones() as usize) else {
                continue;
            };
            let Some(&cap) = caps.get(count).filter(|&&cap| cap > 0) else {
                continue;
            };
            for v in vertices(self.cherry_edges(core) & !edges) {
                if edge_costs[v] < cap {
                    edges |= 1 << v;
                }
            }
            if edges.count_ones() > EDGE_LIMIT {
                return Ok(None);
            }
        }

        // Any physical improvement uses only these edges. Do not claim that every
        // surviving disjoint subset is attainable, or that its cherry sum is a DP minimum.
        let mut prices = Vec::new();
        for v in vertices(edges) {
            let cherry = self.layout.parent[v] | (1 << v);
            let proper = if cherry == self.layout.support {
                BigUint::zero()
            } else {
                exact_charge(case, cherry).map_err(Halt::Error)?
            };
            prices.push((cherry, proper));
        }
        let mut seeds = Vec::new();
        for subset in 1usize..(1 << prices.len()) {
            self.budget.step(1)?;
            let mut used = 0;
            let mut lower = root_cost.clone();
            let mut cherries = Vec::new();
            for (i, (cherry, price)) in prices.iter().enumerate() {
                if subset & (1 << i) == 0 {
                    continue;
                }
                if used & *cherry != 0 {
                    break;
                }
                used |= *cherry;
                cherries.push(*cherry);
                lower += price;
            }
            if cherries.len() == subset.count_ones() as usize && lower < *incumbent {
                cherries.sort_unstable();
                seeds.push(SeedBound { cherries, lower });
            }
        }
        seeds.sort_unstable_by(|a, b| a.cherries.cmp(&b.cherries));
        Ok(Some((edges, seeds)))
    }

    fn cherry_edges(&self, core: Mask) -> Mask {
        if core.is_power_of_two() {
            self.layout
                .leaves
                .iter()
                .filter(|p| p.anchor == core)
                .fold(0, |edges, p| edges | (1 << p.vertex))
        } else {
            debug_assert_eq!(core.count_ones(), 2);
            self.layout.child_edge(core)
        }
    }

    fn mark_cherries(
        &self,
        dst: &mut SeedRow,
        state: State,
        cap: u64,
        edge_costs: &[u64; VERTICES],
        stored: &mut usize,
        limit: usize,
    ) -> Attempt<()> {
        let core = self.rows[state.row].core;
        // Each candidate pendant cherry includes its physical core anchor.
        for v in vertices(self.cherry_edges(core)) {
            if edge_costs[v] < cap {
                store_seed(dst, 1 << v, edge_costs[v], stored, limit)?;
            }
        }
        Ok(())
    }

    fn width(&self, row: usize) -> usize {
        usize::from(self.rows[row].width)
    }
}

struct Outside {
    rows: Vec<Option<Box<[u64]>>>,
    labels: usize,
    reached: usize,
    pure: Option<Vec<Mask>>,
    pure_labels: usize,
    lowest: Option<Vec<Mask>>,
}

impl Outside {
    fn mark_pure(&mut self, state: State) {
        let pure = self
            .pure
            .as_mut()
            .expect("only a fixed outside chart marks pure operands");
        let bit = (1 as Mask) << state.count;
        let flags = &mut pure[state.row];
        self.pure_labels += usize::from(*flags & bit == 0);
        *flags |= bit;
    }

    fn record_lowest(&mut self, left: Option<Mask>, right: Option<Mask>) {
        const MAX_OPERANDS: usize = 64;
        // One exact physical operand covers this junction under one-wing contraction.
        // The opposite half need not lift uniquely and is not constrained by the minor.
        let operand = [left, right]
            .into_iter()
            .flatten()
            .min_by_key(|mask| (mask.count_ones(), *mask));
        let Some(operand) = operand else {
            self.lowest = None;
            return;
        };
        let Some(operands) = self.lowest.as_mut() else {
            return;
        };
        if operands.contains(&operand) {
            return;
        }
        if operands.len() == MAX_OPERANDS {
            self.lowest = None;
        } else {
            operands.push(operand);
        }
    }

    fn is_pure(&self, row: usize, count: u32) -> bool {
        let pure = self
            .pure
            .as_ref()
            .expect("fixed outside chart records pure labels");
        pure[row] & ((1 as Mask) << count) != 0
    }

    fn raise(&mut self, state: State, width: usize, cap: u64, limit: usize) -> Attempt<()> {
        let row = &mut self.rows[state.row];
        if row.is_none() {
            debit(&mut self.labels, width, limit)?;
            *row = Some(vec![0; width].into_boxed_slice());
        }
        let slot = &mut row.as_mut().expect("outside row allocated above")[state.count];
        // A projected label can have many physical outside contexts: keep the largest cap.
        *slot = (*slot).max(cap);
        Ok(())
    }
}

type SeedRow = HashMap<Mask, u64>;

fn store_seed(
    dst: &mut SeedRow,
    mask: Mask,
    value: u64,
    stored: &mut usize,
    limit: usize,
) -> Attempt<()> {
    match dst.entry(mask) {
        Entry::Occupied(mut entry) => {
            *entry.get_mut() = (*entry.get()).min(value);
        }
        Entry::Vacant(entry) => {
            debit(stored, 1, limit)?;
            entry.insert(value);
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Arc {
    left: State,
    right: Option<State>,
}

struct ArcChoices {
    count: usize,
    append: Option<State>,
    cuts: Cuts,
    splits: Option<(usize, usize, std::ops::RangeInclusive<usize>)>,
}

impl ArcChoices {
    fn new(chart: &Chart<'_, '_, 1>, state: State) -> Self {
        Self {
            count: state.count,
            append: state
                .count
                .checked_sub(1)
                .map(|count| State::new(state.row, count)),
            cuts: Cuts::new(chart.rows[state.row].core),
            splits: None,
        }
    }

    fn next(&mut self, chart: &mut Chart<'_, '_, 1>) -> Attempt<Option<Arc>> {
        if let Some(left) = self.append.take() {
            chart.budget.step(1)?;
            return Ok(Some(Arc { left, right: None }));
        }
        loop {
            if let Some((l, r, slots)) = &mut self.splits {
                if let Some(count) = slots.next() {
                    chart.budget.step(1)?;
                    return Ok(Some(Arc {
                        left: State::new(*l, count),
                        right: Some(State::new(*r, self.count - count)),
                    }));
                }
            }
            let Some((left, right)) = self.cuts.next(chart.layout) else {
                return Ok(None);
            };
            chart.budget.step(1)?;
            let (Some(l), Some(r)) = (chart.supports(left), chart.supports(right)) else {
                continue;
            };
            let start = self.count.saturating_sub(chart.width(r) - 1);
            let end = self.count.min(chart.width(l) - 1);
            self.splits = Some((l, r, start..=end));
        }
    }
}

struct Materialized {
    support: Mask,
    cost: BigUint,
    plan: JoinTree,
}

struct ReplayRecord {
    cost: BigUint,
    split: Option<Arc>,
}

struct Replay<'c, 'a, 'd, O> {
    chart: &'c mut Chart<'a, 'd, 1>,
    case: &'a PreparedCase<O>,
    entries: HashMap<State, ReplayRecord>,
    bytes: usize,
}

impl<O: CardinalityOracle> Replay<'_, '_, '_, O> {
    fn solve(&mut self, state: State) -> Attempt<BigUint> {
        if let Some(record) = self.entries.get(&state) {
            return Ok(record.cost.clone());
        }
        self.chart.budget.step(1)?;
        let grid = self.chart.grid;
        let core = self.chart.rows[state.row].core;
        let size = core.count_ones() as usize + state.count;
        let (cost, split) = if size == 1 {
            (BigUint::zero(), None)
        } else {
            let support = self.representative(core, state.count);
            let charge = if support == self.chart.layout.support {
                BigUint::zero()
            } else {
                exact_charge(self.case, support).map_err(Halt::Error)?
            };
            let node_grid = grid.down_scaled(&charge, &self.case.scale);
            let inside = self.chart.inside(state);
            // Every concrete join charge loses less than one unit. A truly optimal arc
            // can be above the grid optimum, but by no more than the number of joins.
            let threshold = (inside + size as u64 - 1).min(grid.cap - 1);
            let mut best: Option<(BigUint, Arc)> = None;
            let mut arcs = ArcChoices::new(self.chart, state);
            while let Some(arc) = arcs.next(self.chart)? {
                let lower = node_grid
                    + self.chart.inside(arc.left)
                    + arc.right.map_or(0, |right| self.chart.inside(right));
                if lower <= threshold {
                    let mut cost = self.solve(arc.left)?;
                    if let Some(right) = arc.right {
                        cost += self.solve(right)?;
                    }
                    if best.as_ref().is_none_or(|(incumbent, _)| cost < *incumbent) {
                        best = Some((cost, arc));
                    }
                }
            }
            let (best, split) = best.ok_or_else(|| {
                Halt::Error("leaf quotient grid and exact replay disagree on available arcs".into())
            })?;
            (best + charge, Some(split))
        };
        if self.entries.len() >= self.chart.budget.limits.max_seed_labels {
            return Err(Halt::Exhausted);
        }
        const EXACT_BYTES: usize = 8 << 20;
        let payload = usize::try_from(cost.bits().div_ceil(8)).map_err(|_| Halt::Exhausted)?;
        debit(
            &mut self.bytes,
            payload.saturating_add(2 * size_of::<(State, ReplayRecord)>()),
            EXACT_BYTES,
        )?;
        self.entries.try_reserve(1).map_err(|_| Halt::Exhausted)?;
        self.entries.insert(
            state,
            ReplayRecord {
                cost: cost.clone(),
                split,
            },
        );
        Ok(cost)
    }

    fn representative(&self, core: Mask, count: usize) -> Mask {
        self.chart
            .layout
            .leaves
            .iter()
            .filter(|p| p.anchor & core != 0)
            .take(count)
            .fold(core, |mask, p| mask | (1 << p.vertex))
    }

    fn materialize(&mut self, state: State) -> Attempt<Materialized> {
        self.chart.budget.step(1)?;
        let core = self.chart.rows[state.row].core;
        let split = self.entries[&state].split;
        let Some(arc) = split else {
            return Ok(Materialized {
                support: core,
                cost: BigUint::zero(),
                plan: JoinTree::Leaf(core.trailing_zeros() as usize),
            });
        };
        let left = self.materialize(arc.left)?;
        let right = if let Some(right) = arc.right {
            self.materialize(right)?
        } else {
            let leaf = self
                .chart
                .layout
                .leaves
                .iter()
                .find(|p| p.anchor & core != 0 && left.support & (1 << p.vertex) == 0)
                .ok_or_else(|| {
                    Halt::Error("leaf quotient lifting exhausted a pendant inventory".into())
                })?;
            Materialized {
                support: 1 << leaf.vertex,
                cost: BigUint::zero(),
                plan: JoinTree::Leaf(leaf.vertex),
            }
        };
        if left.support & right.support != 0
            || !self.case.graph.crossing(left.support, right.support)
        {
            return Err(Halt::Error(
                "leaf quotient lifting produced an invalid join".into(),
            ));
        }
        let support = left.support | right.support;
        let cost =
            left.cost + right.cost + exact_charge(self.case, support).map_err(Halt::Error)?;
        Ok(Materialized {
            support,
            cost,
            plan: JoinTree::Join(Box::new(left.plan), Box::new(right.plan)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::model::{validate_plan, PreparedInput};
    use super::*;
    use std::time::{Duration, Instant};

    #[test]
    fn quantization_keeps_a_strict_cap_and_an_integer_lower_bound() {
        let scale = BigUint::from(3u8);
        let cap = BigUint::from(11u8);
        let grid = Grid::new(&cap, &scale, 0).unwrap();
        let below = BigUint::from(10u8);
        let lower = grid.down_scaled(&below, &scale);
        assert!(lower < grid.cap);
        assert_eq!(grid.lower_scaled(lower, &scale), below);
        assert_eq!(grid.lower_scaled(grid.cap, &scale), BigUint::from(12u8));
    }

    #[test]
    fn cross_anchor_exact_replay_handles_ties_and_a_non_feasible_cap() {
        let json = br#"{"cases":[{"name":"homogeneous","n":4,"m":3,"edges":[[0,1],[1,2],[2,3]],
            "base_cards":["1","1","1","1"],"edge_selectivities":["1/2","2","1/2"],"card_floor":"1"}]}"#;
        let input: crate::input::InputRoot<'_, Mask> = serde_json::from_slice(json).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected a factorized fixture");
        };
        let full = case.graph.full;
        let deadline = SearchDeadline::new(Instant::now(), None);
        let cap = &case.scale * BigUint::from(3u8);
        let Some(ExactQuotient::Optimum { cost, plan }) =
            exact(&case, full, &cap, &deadline, Limits::default()).unwrap()
        else {
            panic!("the homogeneous quotient must certify the tie");
        };
        assert_eq!(cost, cap);
        assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cap);
        assert!(matches!(
            exact(&case, full, &(&cap - 1u8), &deadline, Limits::default()).unwrap(),
            Some(ExactQuotient::NoImprovement)
        ));
        let cancelled = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
        assert!(exact(&case, full, &cap, &cancelled, Limits::default())
            .unwrap()
            .is_none());
        let tight = Limits {
            max_work: 0,
            ..Limits::default()
        };
        assert!(seed_bounds(&case, full, 0, &cap, &deadline, tight)
            .unwrap()
            .is_none());
        let slack = &cap + &case.scale;
        let ran = with_proper_lower(
            &case,
            full,
            0,
            &slack,
            &deadline,
            Limits::default(),
            |inside| {
                assert_eq!(inside.proper_at(full, 40), 2 << 40);
                assert_eq!(inside.proper_at(0b0111, 40), 1 << 40);
                assert!(inside.seed_bounds()?.is_some());
                assert_eq!(inside.proper_at(full, 40), 2 << 40);
                Ok(())
            },
        )
        .unwrap();
        assert!(ran.is_some());
        assert!(with_proper_lower(
            &case,
            full,
            0,
            &cap,
            &deadline,
            Limits::default(),
            |inside| {
                assert_eq!(inside.proper_at(full, 40), 2 << 40);
                Ok(())
            }
        )
        .unwrap()
        .is_some());
    }

    #[test]
    fn fixed_inventory_bounds_and_outside_cover_all_strict_physical_witnesses() {
        let json = br#"{"cases":[{"name":"fixed-pendant-seeds","n":6,"m":5,
            "edges":[[0,1],[1,2],[2,3],[1,4],[2,5]],
            "base_cards":["1","2","3","4","5/7","11/13"],
            "edge_selectivities":["1/2","2/3","3/4","3","2/5"],"card_floor":"1/3"}]}"#;
        let input: crate::input::InputRoot<'_, Mask> = serde_json::from_slice(json).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected a factorized fixture");
        };
        let support = case.graph.full;
        let seeds = [0b000011, 0b001100];
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut witnesses = Vec::new();
        for plan in physical_plans(&case.graph, support) {
            let mut observed = Vec::new();
            let mut operands = Vec::new();
            let (_, cost) = physical_oracle(&case, &plan, &mut observed, &mut operands);
            observed.sort_unstable();
            if observed == seeds {
                witnesses.push((cost, operands));
            }
        }
        assert!(witnesses.len() > 1, "exercise multiple outside contexts");
        let optimum = witnesses.iter().map(|(cost, _)| cost).min().unwrap();
        let caps: std::collections::BTreeSet<BigUint> = witnesses
            .iter()
            .flat_map(|(cost, _)| [cost.clone(), cost + 1u8])
            .collect();
        let mut compared = 0;
        for cap in &caps {
            assert!(with_fixed_inventory(
                &case,
                support,
                0,
                &seeds,
                cap,
                &deadline,
                Limits::default(),
                |table| {
                    assert!(table.root_lower <= *optimum.min(cap));
                    assert!(
                        !table.eligible(0b010010),
                        "a partial prescribed cherry is not an operand"
                    );
                    for (cost, operands) in &witnesses {
                        if cost >= cap {
                            continue;
                        }
                        for (mask, proper) in operands {
                            assert!(
                                table.eligible(*mask),
                                "missing affordable physical operand {mask:b}"
                            );
                            let lower = BigUint::from(table.proper_at(*mask, 40)) * &case.scale;
                            assert!(lower <= proper << 40usize);
                            compared += 1;
                        }
                    }
                    Ok(())
                }
            )
            .unwrap()
            .is_some());
        }
        assert!(compared > 100);

        let cap = caps.last().unwrap();
        let cover = with_proper_lower(
            &case,
            support,
            0,
            cap,
            &deadline,
            Limits::default(),
            |table| table.seed_cover(),
        )
        .unwrap()
        .unwrap()
        .unwrap();
        assert_eq!(cover.strategy, SeedStrategy::Direct);
        let covers = small_cover_fixture(&case, support, cap, &deadline);
        let matched = covers.iter().find(|seed| seed.cherries == seeds).unwrap();
        let cherry_floor = exact_charge(&case, support).unwrap()
            + exact_charge(&case, seeds[0]).unwrap()
            + exact_charge(&case, seeds[1]).unwrap();
        assert_eq!(matched.lower, cherry_floor);
        assert!(matched.lower <= *optimum);

        let pair = seeds[0];
        let pair_cost = exact_charge(&case, pair).unwrap();
        let pair_cap = &pair_cost + 1u8;
        let pair_cover = small_cover_fixture(&case, pair, &pair_cap, &deadline);
        assert_eq!(pair_cover.len(), 1);
        assert_eq!(pair_cover[0].cherries, [pair]);
        assert_eq!(pair_cover[0].lower, pair_cost);

        let star = 0b010011;
        assert!(with_fixed_inventory(
            &case,
            star,
            0,
            &[],
            cap,
            &deadline,
            Limits::default(),
            |table| {
                assert_eq!(table.root_lower, *cap);
                assert!(!table.eligible(star));
                Ok(())
            }
        )
        .unwrap()
        .is_some());
        let inside_only = Limits {
            max_seed_labels: 0,
            ..Limits::default()
        };
        assert!(with_fixed_inventory(
            &case,
            support,
            0,
            &seeds,
            cap,
            &deadline,
            inside_only,
            |table| {
                assert!(
                    table.eligible(0b010010),
                    "unavailable outside coverage must fail open"
                );
                assert!(!table.outside_complete());
                assert!(table.pure_operand(0b010010));
                Ok(())
            }
        )
        .unwrap()
        .is_some());
        assert!(with_fixed_inventory(
            &case,
            support,
            0,
            &[],
            cap,
            &deadline,
            Limits::default(),
            |table| {
                assert_eq!(table.root_lower, *cap);
                assert!(!table.eligible(support));
                Ok(())
            }
        )
        .unwrap()
        .is_some());
        for singleton in vertices(support).map(|v| 1 << v) {
            assert!(with_fixed_inventory(
                &case,
                singleton,
                0,
                &[],
                cap,
                &deadline,
                Limits::default(),
                |table| {
                    assert!(table.root_lower.is_zero());
                    assert!(table.eligible(singleton));
                    assert_eq!(table.proper_at(singleton, 40), 0);
                    Ok(())
                }
            )
            .unwrap()
            .is_some());
        }
        assert!(with_fixed_inventory(
            &case,
            support,
            0,
            &[3, 6],
            cap,
            &deadline,
            Limits::default(),
            |_| Ok(())
        )
        .is_err());
    }

    #[test]
    fn pure_operand_marks_include_a_single_seed_beside_an_already_bushy_sibling() {
        let json = br#"{"cases":[{"name":"three-seed-path","n":8,"m":7,
            "edges":[[0,1],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7]],
            "base_cards":["1","2","1","2","1","2","1","2"],
            "edge_selectivities":["2","1","3","1","2","1","4"],"card_floor":"1"}]}"#;
        let input: crate::input::InputRoot<'_, Mask> = serde_json::from_slice(json).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected a factorized fixture");
        };
        let full = case.graph.full;
        let seeds = [0b00000011, 0b00011000, 0b11000000];
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut witnesses = Vec::new();
        let mut saw_upper = false;
        for plan in physical_plans(&case.graph, full) {
            let mut observed = Vec::new();
            let mut operands = Vec::new();
            let (_, cost) = physical_oracle(&case, &plan, &mut observed, &mut operands);
            observed.sort_unstable();
            if observed == seeds {
                let mut pure = Vec::new();
                let mut lowest = Vec::new();
                pure_oracle(&plan, &mut pure, &mut lowest, &mut saw_upper);
                witnesses.push((cost, pure, lowest));
            }
        }
        assert!(witnesses.len() > 1);
        assert!(
            saw_upper,
            "the fixture must exercise H1 beside an already-bushy H2"
        );
        let min = &witnesses.iter().min_by_key(|(cost, _, _)| cost).unwrap().0;
        let max = &witnesses.iter().max_by_key(|(cost, _, _)| cost).unwrap().0;
        let mut saw_excluded_prefix = false;
        for cap in [min.clone(), min + 1u8, max + 1u8] {
            let expected: std::collections::BTreeSet<Mask> = witnesses
                .iter()
                .filter(|(cost, _, _)| *cost < cap)
                .flat_map(|(_, pure, _)| pure.iter().copied())
                .collect();
            let lowest: Vec<Mask> = witnesses
                .iter()
                .filter(|(cost, _, _)| *cost < cap)
                .flat_map(|(_, _, pairs)| pairs.iter().copied())
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect();
            assert!(with_fixed_inventory(
                &case,
                full,
                0,
                &seeds,
                &cap,
                &deadline,
                Limits::default(),
                |table| {
                    assert!(table.outside_complete());
                    assert!(table.pure_labels() <= table.outside_labels());
                    assert_eq!(table.lowest_operands(), Some(lowest.as_slice()));
                    if cap == *min {
                        assert_eq!(table.outside_ns(), 0);
                        assert_eq!(table.outside_labels(), 0);
                    }
                    for mask in 1..=full {
                        if !case.graph.connected(mask) {
                            continue;
                        }
                        assert_eq!(
                            table.pure_operand(mask),
                            expected.contains(&mask),
                            "mask {mask:08b} at cap {cap}"
                        );
                        if table.eligible(mask)
                            && !table.pure_operand(mask)
                            && mask.count_ones() > 1
                            && seeds.iter().filter(|&&seed| mask & seed == seed).count() == 1
                        {
                            saw_excluded_prefix = true;
                        }
                    }
                    Ok(())
                }
            )
            .unwrap()
            .is_some());
        }
        assert!(
            saw_excluded_prefix,
            "ordinary linear prefixes must not become pure junctions"
        );
    }

    #[test]
    fn lowest_junction_needs_only_one_unambiguous_pendant_lift() {
        for two_sides in [false, true] {
            let mut edges = vec![
                [0, 1],
                [1, 2],
                [2, 3],
                [3, 4],
                [4, 5],
                [5, 6],
                [6, 7],
                [1, 8],
                [1, 9],
            ];
            if two_sides {
                edges.extend([[4, 10], [4, 11]]);
            }
            let n = edges.len() + 1;
            let json = serde_json::json!({"cases":[{"name":"ambiguous-pendants", "n":n, "m":n-1,
                "edges":edges, "base_cards":vec!["1"; n], "edge_selectivities":vec!["1"; n-1]}]})
            .to_string();
            let input: crate::input::InputRoot<'_, Mask> =
                serde_json::from_slice(json.as_bytes()).unwrap();
            let PreparedInput::Factorized(case) =
                PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
            else {
                panic!("expected a factorized fixture");
            };
            let join = |left, right| JoinTree::Join(Box::new(left), Box::new(right));
            let leaf = JoinTree::Leaf;
            let left = join(join(leaf(0), leaf(1)), leaf(8));
            let mut right = join(leaf(2), join(leaf(3), leaf(4)));
            if two_sides {
                right = join(right, leaf(10));
            }
            let mut lower = join(join(left, right), leaf(9));
            if two_sides {
                lower = join(lower, leaf(11));
            }
            let plan = join(lower, join(leaf(5), join(leaf(6), leaf(7))));
            let cap = validate_plan(&case, &plan).unwrap().scaled_cost + 1u8;
            let seeds = [0b00000011, 0b00011000, 0b11000000];
            let deadline = SearchDeadline::new(Instant::now(), None);
            assert!(with_fixed_inventory(
                &case,
                case.graph.full,
                0,
                &seeds,
                &cap,
                &deadline,
                Limits::default(),
                |table| {
                    assert!(table.outside_complete());
                    assert!(table.pure_operand((1 << 8) | 3));
                    if two_sides {
                        assert!(table.lowest_operands().is_none());
                    } else {
                        assert!(table.lowest_operands().unwrap().contains(&0b00011100));
                    }
                    Ok(())
                }
            )
            .unwrap()
            .is_some());
        }
    }

    fn pure_oracle(
        plan: &JoinTree,
        pure: &mut Vec<Mask>,
        lowest: &mut Vec<Mask>,
        upper: &mut bool,
    ) -> (Mask, usize) {
        match plan {
            JoinTree::Leaf(vertex) => (1 << vertex, 0),
            JoinTree::Join(left, right) => {
                let (left, lh) = pure_oracle(left, pure, lowest, upper);
                let (right, rh) = pure_oracle(right, pure, lowest, upper);
                if lh == 1 && rh == 1 {
                    let l = (left.count_ones(), left);
                    let r = (right.count_ones(), right);
                    lowest.push(l.min(r).1);
                }
                if lh == 1 && rh > 0 {
                    pure.push(left);
                    *upper |= rh > 1;
                }
                if rh == 1 && lh > 0 {
                    pure.push(right);
                    *upper |= lh > 1;
                }
                let support = left | right;
                (support, lh + rh + usize::from(support.count_ones() == 2))
            }
        }
    }

    #[test]
    fn cheap_cherry_guard_only_removes_numerically_saturated_counts() {
        let json = br#"{"cases":[{"name":"cheap-cherry-guard","n":6,"m":5,
            "edges":[[0,1],[1,2],[2,3],[3,4],[4,5]],
            "base_cards":["1","1","1","1","1","1"],
            "edge_selectivities":["1/1000","100","100","100","1/1000"]}]}"#;
        let input: crate::input::InputRoot<'_, Mask> = serde_json::from_slice(json).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(input.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected a factorized fixture");
        };
        let full = case.graph.full;
        let deadline = SearchDeadline::new(Instant::now(), None);
        let limits = Limits::default();
        let layout = Layout::new(&case, full, Projection::Mixed { pinned: 0 }).unwrap();
        let root_cost = exact_charge(&case, full).unwrap();
        let proper = &case.scale * BigUint::from(10u8);
        let incumbent = &root_cost + &proper;
        let (mut chart, top) =
            mixed_chart::<1>(&layout, &root_cost, &incumbent, &case, &deadline, limits).unwrap();
        assert!(chart.cheap.is_some());
        let root_grid = chart.inside(top.unwrap());
        assert!(root_grid < chart.grid.cap);
        let mut plain = Chart::<1>::new(
            &layout,
            Grid::new(&proper, &case.scale, 0).unwrap(),
            &deadline,
            limits,
        );
        let top_plain = plain.build(layout.core).unwrap().unwrap();
        assert_eq!(
            root_grid,
            plain.inside(State::new(top_plain, layout.leaves.len()))
        );
        assert!(chart.build(0b001100).unwrap().is_none());
        let anchored = chart.build(0b000110).unwrap().unwrap();
        assert_eq!(chart.inside(State::new(anchored, 0)), chart.grid.cap);
        assert!(chart.inside(State::new(anchored, 1)) < chart.grid.cap);
    }

    fn small_cover_fixture<O: CardinalityOracle>(
        case: &PreparedCase<O>,
        support: Mask,
        incumbent: &BigUint,
        deadline: &SearchDeadline,
    ) -> Vec<SeedBound> {
        let layout = Layout::new(case, support, Projection::Mixed { pinned: 0 }).unwrap();
        let root_cost = exact_charge(case, support).unwrap();
        let (mut chart, top) = mixed_chart::<1>(
            &layout,
            &root_cost,
            incumbent,
            case,
            deadline,
            Limits::default(),
        )
        .unwrap();
        let outside = chart
            .outside(top.unwrap(), Limits::default().max_seed_labels, 2)
            .unwrap();
        let edge_costs = chart.grid_cherry_prices(case).unwrap();
        chart
            .small_edge_cover(case, &outside, &edge_costs, &root_cost, incumbent)
            .unwrap()
            .unwrap()
            .1
    }

    fn physical_plans(graph: &super::super::model::Graph, support: Mask) -> Vec<JoinTree> {
        if support.is_power_of_two() {
            return vec![JoinTree::Leaf(support.trailing_zeros() as usize)];
        }
        let mut plans = Vec::new();
        let anchor = 1 << support.trailing_zeros();
        let mut left = (support - 1) & support;
        while left != 0 {
            let right = support ^ left;
            if left & anchor != 0
                && graph.connected(left)
                && graph.connected(right)
                && graph.crossing(left, right)
            {
                let right_plans = physical_plans(graph, right);
                for a in physical_plans(graph, left) {
                    for b in &right_plans {
                        plans.push(JoinTree::Join(Box::new(a.clone()), Box::new(b.clone())));
                    }
                }
            }
            left = (left - 1) & support;
        }
        plans
    }

    fn physical_oracle<O: CardinalityOracle>(
        case: &PreparedCase<O>,
        plan: &JoinTree,
        seeds: &mut Vec<Mask>,
        operands: &mut Vec<(Mask, BigUint)>,
    ) -> (Mask, BigUint) {
        if let JoinTree::Join(left, right) = plan {
            let (left, l) = physical_oracle(case, left, seeds, operands);
            let (right, r) = physical_oracle(case, right, seeds, operands);
            let support = left | right;
            if support.count_ones() == 2 {
                seeds.push(support);
            }
            let proper = l + r;
            operands.push((support, proper.clone()));
            (support, proper + exact_charge(case, support).unwrap())
        } else if let JoinTree::Leaf(vertex) = plan {
            let bit = 1 << vertex;
            operands.push((bit, BigUint::zero()));
            (bit, BigUint::zero())
        } else {
            unreachable!("binary join plan")
        }
    }
}

//! Startup-agenda exits on connected graphs and a root-only tree certificate.
//! All charges are integers in the case oracle’s common scale. Nothing in this
//! chart is a restriction on cherry counts after a quotient or a forced peel.

use std::borrow::Borrow;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::time::Instant;

use num_bigint::BigUint;
use num_traits::Zero;
use serde::Serialize;

#[path = "startup_linear.rs"]
mod linear;
#[path = "startup_peel.rs"]
mod peel;
use super::cardinality::{CardinalityOracle, FactorizedTreeData};
use super::model::{JoinTree, Mask, PreparedCase, SearchDeadline};

const SETTLEMENT_LIMIT: usize = 350;
const STEP_LIMIT: usize = 2048;
const MAX_SLICE_MS: u64 = 120;

#[derive(Default, Serialize)]
pub(super) struct Stats {
    pub(super) oracle_reads: u64,
    inside_ns: u128,
    elapsed_ns: u128,
    settled: [usize; 3],
    generated: [usize; 3],
    active_masks: usize,
    splits: usize,
    saturated: usize,
    steps: usize,
    envelopes: usize,
    linear_calls: usize,
    complete: bool,
}

#[derive(Default)]
pub(super) struct Outcome {
    pub(super) best: Option<(BigUint, JoinTree)>,
    pub(super) complete: bool,
    pub(super) stats: Stats,
    pub(super) fallback: Option<Bounds>,
}

#[derive(Debug)]
enum Stop {
    Yield,
    Input(String),
}

// A slice ending anywhere in a scan unwinds the entire local proof. The
// caller can still replay a feasible plan from an earlier completed step.
fn check(deadline: &SearchDeadline) -> Result<(), Stop> {
    if deadline.reached_now() {
        Err(Stop::Yield)
    } else {
        Ok(())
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Class {
    Leaf,
    One,
    Two,
    Many,
}
use Class::*;

const CLASSES: [Class; 3] = [One, Two, Many];

impl Class {
    fn combine(self, other: Self) -> Self {
        match self as usize + other as usize {
            0 | 1 => One,
            2 => Two,
            _ => Many,
        }
    }

    fn fits(self, size: u32) -> bool {
        if self == Leaf {
            size == 1
        } else {
            size >= 2 * self as u32
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct State(Mask, Class);

#[derive(Default)]
struct Exit {
    threshold: Option<BigUint>, // None = +infinity (agenda exhausted)
    settled_size: u32,
    child_cover: u32,
}

impl Exit {
    fn boundary(k: Class, sizes: [u32; 4], threshold: Option<BigUint>) -> Self {
        let settled_size = sizes[k as usize];
        let mut child_cover = 0;
        for i in [Leaf, One, Two, Many] {
            for j in [Leaf, One, Two, Many] {
                let (a, b) = (sizes[i as usize], sizes[j as usize]);
                if i.combine(j) == k && a != 0 && b != 0 {
                    child_cover = child_cover.max(a + b);
                }
            }
        }
        if settled_size == 0 {
            child_cover = 2 * sizes.into_iter().max().unwrap();
        }
        Self {
            threshold,
            settled_size,
            child_cover,
        }
    }

    fn price(&self, size: u32, p: &BigUint) -> Option<BigUint> {
        // Only beyond H can we force an exit in a *proper* subtree. In
        // particular the root of an all-ones three-vertex path can itself exit.
        if size > self.child_cover {
            Some(p + self.threshold.as_ref()?)
        } else if size > self.settled_size {
            Some(p.max(self.threshold.as_ref()?).clone())
        } else {
            Some(p.clone())
        }
    }
}

// A completed agenda still bounds every connected subtree if the outside
// search yields. Above the largest child cover, every possible class must
// pay its exit strictly below the root. Exhausted classes are impossible there.
struct ProperFloor {
    cover: u32,
    cost: BigUint,
}

impl ProperFloor {
    fn common(exits: &[Exit]) -> Self {
        Self {
            cover: exits.iter().map(|x| x.child_cover).max().unwrap(),
            cost: exits
                .iter()
                .filter_map(|x| x.threshold.as_ref())
                .min()
                .cloned()
                .unwrap_or_default(),
        }
    }

    fn get(&self, size: u32) -> Option<&BigUint> {
        (size > self.cover).then_some(&self.cost)
    }
}

struct ActivePrices {
    proper: BigUint,
    nonlinear: Option<BigUint>,
}

pub(super) struct Bounds {
    pub(super) linear_root: BigUint,
    any: ProperFloor,
    nonlinear: ProperFloor,
    active: HashMap<Mask, ActivePrices>,
}

impl Bounds {
    fn collect<O: CardinalityOracle>(search: &Search<O>) -> Self {
        let mut active = HashMap::with_capacity(search.rows.len());
        for (&mask, row) in &search.rows {
            if mask.count_ones() <= 2 {
                continue;
            }
            // Even a capped or interrupted step leaves a valid lower bound,
            // not necessarily a witness. An absent class is impossible.
            let root = &search.cards.cache[&mask];
            let proper = |first: Class| {
                row[first as usize..]
                    .iter()
                    .flatten()
                    .map(|cell| &cell.lower)
                    .min()
                    .map(|x| x - root)
            };
            active.insert(
                mask,
                ActivePrices {
                    proper: proper(One).expect("every connected tree has a linear plan"),
                    nonlinear: proper(Two),
                },
            );
        }
        Self {
            linear_root: search
                .rows
                .get(&search.cards.case.graph.full)
                .and_then(|row| row[One as usize].as_ref())
                .map(|cell| cell.lower.clone())
                .unwrap_or_default(),
            any: ProperFloor::common(&search.exits[One as usize..]),
            nonlinear: ProperFloor::common(&search.exits[Two as usize..]),
            active,
        }
    }

    pub(super) fn proper(&self, size: u32) -> Option<&BigUint> {
        self.any.get(size)
    }

    pub(super) fn nonlinear_proper(&self, size: u32) -> Option<&BigUint> {
        self.nonlinear.get(size)
    }

    pub(super) fn active_proper(&self, mask: Mask) -> Option<&BigUint> {
        self.active.get(&mask).map(|p| &p.proper)
    }

    pub(super) fn excludes_multi(&self, mask: Mask, root: &BigUint, cap: &BigUint) -> bool {
        if let Some(price) = self.active.get(&mask) {
            return price.nonlinear.as_ref().is_none_or(|x| root + x >= *cap);
        }
        self.nonlinear
            .get(mask.count_ones())
            .is_some_and(|x| root + x >= *cap)
    }
}

// Both matchings use this routine, with different sorted nonnegative weights:
// raw cherry bills outside M for startup, P(e)-lambda(e) inside S for activation.
fn matching(edges: &[(BigUint, Mask)], available: Mask, need: usize) -> Option<BigUint> {
    if need == 0 {
        return Some(BigUint::ZERO);
    }
    let mut best = None;
    for (pos, (x, e)) in edges.iter().enumerate() {
        if e & available != *e {
            continue;
        }
        if need == 1 {
            return Some(x.clone());
        }
        if best.as_ref().is_some_and(|b| x * (need as u32) >= *b) {
            break;
        }
        if let Some(y) = matching(&edges[pos + 1..], available ^ e, need - 1) {
            let sum = x + y;
            if best.as_ref().is_none_or(|b| sum < *b) {
                best = Some(sum);
            }
        }
    }
    best
}

// Bound retained chart labels even when a short slice encounters a huge
// denominator. Every scaled price is a sum of <= 2n products; dropping all
// denominators gives a common bit ceiling. Charge slot/heap slack as well.
fn label_budget(bits: u64) -> usize {
    const BYTES: u64 = 64 << 20;
    (BYTES / (256 + 2 * bits.div_ceil(8))) as usize
}

struct Cards<'a, O> {
    case: &'a PreparedCase<O>,
    deadline: &'a SearchDeadline,
    cache: HashMap<Mask, BigUint>,
    labels: usize,
}

impl<O: CardinalityOracle> Cards<'_, O> {
    fn reserve(&mut self, count: usize) -> Result<(), Stop> {
        self.labels = self.labels.checked_sub(count).ok_or(Stop::Yield)?;
        Ok(())
    }

    fn get(&mut self, mask: Mask) -> Result<&BigUint, Stop> {
        use std::collections::hash_map::Entry;
        match self.cache.entry(mask) {
            Entry::Occupied(value) => Ok(value.into_mut()),
            Entry::Vacant(slot) => {
                check(self.deadline)?;
                self.labels = self.labels.checked_sub(1).ok_or(Stop::Yield)?;
                let p = self.case.card(mask).map_err(Stop::Input)?;
                Ok(slot.insert(p.borrow().clone()))
            }
        }
    }
}

struct Agenda<'a> {
    target: Class,
    raw: &'a [(BigUint, Mask)],
    best: HashMap<State, BigUint>,
    queue: BinaryHeap<Reverse<(BigUint, State, BigUint)>>,
}

impl<'a> Agenda<'a> {
    fn new(target: Class, raw: &'a [(BigUint, Mask)]) -> Self {
        Self {
            target,
            raw,
            best: HashMap::new(),
            queue: BinaryHeap::new(),
        }
    }

    fn propose(&mut self, state: State, paid: BigUint) {
        if self.best.get(&state).is_some_and(|old| *old <= paid) {
            return;
        }
        let missing = self.target as usize - state.1 as usize;
        // Any completion needs these disjoint cherries outside this support.
        // A sibling pays for the reduction in missing cost at its parent,
        // hence priorities are monotone on graphs with nonnegative charges.
        if let Some(extra) = matching(self.raw, !state.0, missing) {
            self.best.insert(state, paid.clone());
            self.queue.push(Reverse((&paid + extra, state, paid)));
        }
    }

    fn settle<O: CardinalityOracle>(
        &mut self,
        cards: &mut Cards<O>,
        limit: usize,
        stats: &mut Stats,
    ) -> Result<Exit, Stop> {
        let graph = &cards.case.graph;
        let k = self.target;
        let mut sizes = [1, 0, 0, 0];
        let mut fixed: Vec<(State, BigUint)> = Vec::new();
        let mut incident: Vec<Vec<usize>> = vec![vec![]; graph.n];
        for (v, list) in incident.iter_mut().enumerate() {
            list.push(v);
            fixed.push((State(1 << v, Leaf), BigUint::ZERO));
        }
        // Per proposal: best paid, queue paid, and queue priority. Reclaim
        // this chart’s slots on completion; card entries survive the chart.
        let mut proposals = 0;
        for (x, e) in self.raw {
            cards.reserve(3)?;
            proposals += 1;
            self.propose(State(*e, One), x.clone());
        }
        let threshold = loop {
            check(cards.deadline)?;
            let Some(Reverse((priority, state @ State(m, i), x))) = self.queue.pop() else {
                break None;
            };
            if self.best[&state] != x {
                continue;
            }
            let size = m.count_ones();
            if fixed.len() - graph.n >= limit || size as usize >= (graph.n / 4).max(3) {
                break Some(priority);
            }
            sizes[i as usize] = sizes[i as usize].max(size);
            for u in vertices(graph.neighbors(m)) {
                check(cards.deadline)?;
                for &idx in &incident[u] {
                    let (State(a, j), y) = &fixed[idx];
                    let parent = i.combine(*j);
                    if parent > k || m & a != 0 {
                        continue;
                    }
                    let union = m | a;
                    cards.reserve(3)?;
                    proposals += 1;
                    self.propose(State(union, parent), &x + y + cards.get(union)?);
                }
            }
            for v in vertices(m) {
                incident[v].push(fixed.len());
            }
            fixed.push((state, x));
        };
        cards.labels += 3 * proposals;
        stats.settled[k as usize - 1] = fixed.len() - graph.n;
        stats.generated[k as usize - 1] = self.best.len();
        Ok(Exit::boundary(k, sizes, threshold))
    }
}

// One label covers every compatible class pair on an edge. On activation
// reprice the entire edge: the minimizing pair need not stay the same.
struct Queue {
    cuts: BinaryHeap<Reverse<(BigUint, Mask)>>,
    // All omitted cuts cost at least this much. This is a lower bound only,
    // never a witness. A later, looser request must reopen the scan.
    saturated: Option<BigUint>,
}

impl Queue {
    fn needs_refill(&self, cap: &BigUint) -> bool {
        self.saturated.as_ref().is_some_and(|floor| {
            floor < cap && self.cuts.peek().is_none_or(|Reverse((x, _))| x > floor)
        })
    }
}

fn cheapest(
    k: Class,
    left: [Option<&BigUint>; 4],
    right: [Option<&BigUint>; 4],
) -> Option<(BigUint, Class, Class)> {
    let mut best = None;
    for i in [Leaf, One, Two, Many] {
        let Some(x) = left[i as usize] else { continue };
        let candidate = CLASSES
            .into_iter()
            .filter(|&j| i.combine(j) == k)
            .filter_map(|j| right[j as usize].map(|y| (y, j)))
            .min();
        if let Some((y, j)) = candidate {
            let price = x + y;
            if best.as_ref().is_none_or(|(old, _, _)| price < *old) {
                best = Some((price, i, j));
            }
        }
    }
    best
}

struct Cell {
    lower: BigUint,
    plan: Option<JoinTree>,
    queue: Option<Queue>,
}

impl Cell {
    fn new(lower: BigUint, plan: Option<JoinTree>) -> Self {
        Self {
            lower,
            plan,
            queue: None,
        }
    }
}

// Proper exits are disjoint from a large child’s root charge. Singleton
// peels retain every cherry; a genuine fork only guarantees that the larger
// child has at least one. Neither argument uses a tree edge bijection.
pub(super) struct WingExits {
    pub(super) any: BigUint,
    pub(super) nonlinear: BigUint,
}

pub(super) fn wing_exits<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    raw: &[(BigUint, Mask)],
    deadline: &SearchDeadline,
    reads: &mut u64,
) -> Result<Option<WingExits>, String> {
    let product = case.cyclic_product().expect("cyclic product");
    let mut bits = product
        .bases()
        .iter()
        .map(|b| b.numerator.bits())
        .sum::<u64>();
    for (_, edge) in raw {
        let mut ends = vertices(*edge);
        if let Some(q) = product.edge_factor(ends.next().unwrap(), ends.next().unwrap()) {
            bits += q.numerator.bits();
        }
    }
    let mut cards = Cards {
        case,
        deadline,
        cache: HashMap::new(),
        labels: label_budget(case.scale.bits() + 8 + bits),
    };
    let mut exits = Vec::with_capacity(CLASSES.len());
    for k in CLASSES {
        match Agenda::new(k, raw).settle(&mut cards, SETTLEMENT_LIMIT, &mut Stats::default()) {
            Ok(exit) => exits.push(exit),
            Err(Stop::Yield) => {
                *reads += cards.cache.len() as u64;
                return Ok(None);
            }
            Err(Stop::Input(message)) => return Err(message),
        }
    }
    *reads += cards.cache.len() as u64;
    let zero = BigUint::ZERO;
    let floor = |classes: &[Exit], size: u32| {
        classes
            .iter()
            .filter_map(|exit| {
                if size > exit.child_cover {
                    exit.threshold.as_ref()
                } else {
                    Some(&zero)
                }
            })
            .min()
            .cloned()
            .unwrap_or_default()
    };
    // Even after the first peel the larger side has at least floor(n/2)
    // vertices; after two singleton peels the nonlinear child has n - 2.
    let n = case.graph.full.count_ones();
    Ok(Some(WingExits {
        any: floor(&exits, n / 2),
        nonlinear: floor(&exits[1..], n - 2),
    }))
}

pub(super) fn linear_tree(order: &[usize]) -> JoinTree {
    order[1..]
        .iter()
        .fold(JoinTree::Leaf(order[0]), |plan, &v| {
            JoinTree::Join(Box::new(plan), Box::new(JoinTree::Leaf(v)))
        })
}

struct Search<'a, O> {
    cards: Cards<'a, O>,
    tree: &'a FactorizedTreeData,
    raw: Vec<(BigUint, Mask)>,
    deltas: Vec<(BigUint, Mask)>,
    exits: [Exit; 4],
    // Absent row: use symbolic priorities. Absent cell in a row: impossible.
    rows: HashMap<Mask, [Option<Cell>; 4]>,
    stats: Stats,
    peels: Vec<Mask>,
    partial_linear: Option<(BigUint, JoinTree)>,
}

impl<'a, O: CardinalityOracle> Search<'a, O> {
    fn new(
        case: &'a PreparedCase<O>,
        tree: &'a FactorizedTreeData,
        deadline: &'a SearchDeadline,
    ) -> Self {
        let bits = tree
            .raw_bases
            .iter()
            .chain(&tree.rooting.parent_edge)
            .fold(case.scale.bits() + 8, |bits, f| bits + f.numerator.bits());
        Self {
            cards: Cards {
                case,
                deadline,
                cache: HashMap::new(),
                labels: label_budget(bits),
            },
            tree,
            raw: Vec::new(),
            deltas: Vec::new(),
            exits: Default::default(),
            rows: HashMap::new(),
            stats: Stats::default(),
            peels: Vec::new(),
            partial_linear: None,
        }
    }

    fn startup(&mut self, limit: usize) -> Result<(), Stop> {
        let mut raw = Vec::with_capacity(self.tree.n - 1);
        for (u, neighbors) in self.tree.adj_lam.iter().enumerate() {
            for (v, lambda) in neighbors {
                if u < *v {
                    let edge = (1 << u) | (1 << v);
                    let p = self.cards.get(edge)?;
                    self.deltas.push((p - lambda, edge));
                    raw.push((p.clone(), edge));
                }
            }
        }
        raw.sort_unstable();
        self.deltas.sort_unstable();
        for k in CLASSES {
            self.exits[k as usize] =
                Agenda::new(k, &raw).settle(&mut self.cards, limit, &mut self.stats)?;
        }
        self.raw = raw;
        Ok(())
    }

    fn activate(&mut self, m: Mask) -> Result<(), Stop> {
        if self.rows.contains_key(&m) {
            return Ok(());
        }
        check(self.cards.deadline)?;
        self.cards.reserve(4)?;
        let size = m.count_ones();
        let mut row = [None, None, None, None];
        if size <= 2 {
            let k = if size == 1 { Leaf } else { One };
            let p = if k == Leaf {
                BigUint::ZERO
            } else {
                self.cards.get(m)?.clone()
            };
            row[k as usize] = Some(Cell::new(
                p,
                Some(linear_tree(&vertices(m).collect::<Vec<_>>())),
            ));
        } else {
            let p = self.cards.get(m)?;
            // Each edge is charged once. Replace a possible root lambda by P(m)
            // and independently strengthen k disjoint cherries by their deltas.
            let mut base = p.clone();
            let mut largest = &BigUint::ZERO;
            for u in vertices(m) {
                for (v, lambda) in &self.tree.adj_lam[u] {
                    if u < *v && m & (1 << v) != 0 {
                        base += lambda;
                        largest = largest.max(lambda);
                    }
                }
            }
            base -= largest;
            for k in CLASSES {
                if !k.fits(size) {
                    break;
                }
                let Some(extra) = matching(&self.deltas, m, k as usize) else {
                    break;
                };
                if let Some(price) = self.exits[k as usize].price(size, p) {
                    row[k as usize] = Some(Cell::new(price.max(&base + extra), None));
                }
            }
        }
        self.rows.insert(m, row);
        Ok(())
    }

    fn cell(&self, State(m, k): State) -> Option<&Cell> {
        self.rows[&m][k as usize].as_ref()
    }

    fn slot(&mut self, State(m, k): State) -> &mut Option<Cell> {
        &mut self.rows.get_mut(&m).unwrap()[k as usize]
    }

    fn active_prices(&self, m: Mask) -> [Option<&BigUint>; 4] {
        self.rows[&m]
            .each_ref()
            .map(|c| c.as_ref().map(|c| &c.lower))
    }

    fn prices(&mut self, m: Mask) -> Result<[Option<BigUint>; 4], Stop> {
        if let Some(row) = self.rows.get(&m) {
            return Ok(std::array::from_fn(|i| {
                row[i].as_ref().map(|c| c.lower.clone())
            }));
        }
        let size = m.count_ones();
        if size == 1 {
            return Ok([Some(BigUint::ZERO), None, None, None]);
        }
        let p = self.cards.get(m)?;
        let mut prices = [None, None, None, None];
        for k in CLASSES {
            if k.fits(size) {
                prices[k as usize] = self.exits[k as usize].price(size, p);
            }
        }
        Ok(prices)
    }

    fn splits(&mut self, State(m, k): State, cap: &BigUint) -> Result<Queue, Stop> {
        let mut entries = Vec::new();
        let mut saturated = None;
        for u in vertices(m) {
            let v = self.tree.rooting.parent[u];
            if v == u || m & (1 << v) == 0 {
                continue;
            }
            check(self.cards.deadline)?;
            let mut a = self.tree.rooting.side(m, u, v);
            let mut b = m ^ a;
            if a.count_ones() > b.count_ones() {
                std::mem::swap(&mut a, &mut b);
            }
            let left = self.prices(a)?;
            if left.iter().flatten().all(|x| x >= cap) {
                saturated.get_or_insert_with(|| cap.clone());
                self.stats.saturated += 1;
                continue;
            }
            let right = self.prices(b)?;
            if let Some((price, _, _)) = cheapest(
                k,
                left.each_ref().map(Option::as_ref),
                right.each_ref().map(Option::as_ref),
            ) {
                if price >= *cap {
                    saturated.get_or_insert_with(|| cap.clone());
                    self.stats.saturated += 1;
                } else {
                    entries.push(Reverse((price, a)));
                }
            }
        }
        self.cards
            .reserve(entries.len() + usize::from(saturated.is_some()))?;
        self.stats.splits += entries.len();
        Ok(Queue {
            cuts: BinaryHeap::from(entries),
            saturated,
        })
    }

    fn linear(&mut self, m: Mask, cap: &BigUint) -> Result<Cell, Stop> {
        check(self.cards.deadline)?;
        self.stats.linear_calls += 1;
        // The first join is a cherry, separate from the root (|m| >= 3).
        // Either endpoint can start its order. Cover only affordable edges:
        // no order outside this cover can attain a value below the cap.
        let remaining = cap - self.cards.get(m)?;
        let mut starts = 0;
        let adj = &self.cards.case.graph.adjacency;
        for (price, edge) in &self.raw {
            if price >= &remaining {
                break;
            }
            if edge & m == *edge && edge & starts == 0 {
                let start = vertices(*edge)
                    .max_by_key(|&u| (adj[u] & m).count_ones())
                    .unwrap();
                starts |= 1 << start;
            }
        }
        let mut best = None;
        let result = linear::price(
            self.tree,
            m,
            starts,
            &self.cards.case.scale,
            self.cards.deadline,
            &mut best,
        );
        if let Some((cost, order)) = best.filter(|(cost, _)| cost < cap) {
            let plan = linear_tree(&order);
            if result.is_err() && m == self.cards.case.graph.full {
                self.partial_linear = Some((cost, plan));
            } else {
                result?;
                return Ok(Cell::new(cost, Some(plan)));
            }
        }
        result?;
        Ok(Cell::new(cap.clone(), None))
    }

    fn try_envelope(
        &mut self,
        State(m, k): State,
        best: &BigUint,
        queue: &Queue,
    ) -> Result<(), Stop> {
        // Depth-limited agendas already have long prefixes. Reserve the
        // extra convolution for those stopped early by their state budget.
        if self.stats.settled[k as usize - 1] < SETTLEMENT_LIMIT {
            return Ok(());
        }
        if self.stats.steps < 16 || self.peels.len() >= 2 || self.peels.contains(&m) {
            return Ok(());
        }
        let exit = &self.exits[k as usize];
        let Some(threshold) = &exit.threshold else {
            return Ok(());
        };
        if m.count_ones() <= exit.child_cover || self.cards.cache[&m] > threshold * 2u32 {
            return Ok(());
        }
        let cutoff = best + threshold;
        // The current cheapest singleton split has already been popped.
        if !queue
            .cuts
            .iter()
            .any(|Reverse((x, a))| a.is_power_of_two() && *x < cutoff)
        {
            return Ok(());
        }
        let bounds = peel::envelope(self.tree, &mut self.cards, &self.exits, m)?;
        self.peels.push(m);
        for (class, price) in [Two, Many].into_iter().zip(bounds) {
            if let (Some(cell), Some(price)) = (self.slot(State(m, class)), price) {
                if cell.lower < price {
                    cell.lower = price;
                }
            }
        }
        Ok(())
    }

    fn step(&mut self, key @ State(m, k): State, cap: &BigUint) -> Result<(), Stop> {
        debug_assert!(self.cell(key).unwrap().lower < *cap);
        if k == One {
            let cell = self.linear(m, cap)?;
            debug_assert!(cell.lower >= self.cell(key).unwrap().lower);
            *self.slot(key) = Some(cell);
            return Ok(());
        }
        let remaining = cap - &self.cards.cache[&m];
        let saved = self.slot(key).as_mut().unwrap().queue.take();
        let mut expanded = saved.is_none();
        let mut queue = match saved {
            Some(q) => q,
            None => self.splits(key, &remaining)?,
        };
        loop {
            check(self.cards.deadline)?;
            if queue.needs_refill(&remaining) {
                self.cards.labels += queue.cuts.len() + 1;
                queue = self.splits(key, &remaining)?;
                expanded = true;
            }
            let Some(Reverse((old, left_mask))) = queue.cuts.pop() else {
                *self.slot(key) = queue.saturated.map(|_| Cell::new(cap.clone(), None));
                return Ok(());
            };
            if old >= remaining {
                *self.slot(key) = Some(Cell::new(cap.clone(), None));
                return Ok(());
            }
            let right_mask = m ^ left_mask;
            self.activate(left_mask)?;
            self.activate(right_mask)?;
            let Some((current, i, j)) = cheapest(
                k,
                self.active_prices(left_mask),
                self.active_prices(right_mask),
            ) else {
                continue;
            };
            // The rechecked head covers every class pair and every edge,
            // including the saturated ones. Only attained children give a plan.
            debug_assert!(current >= old);
            if current > old {
                queue.cuts.push(Reverse((current, left_mask)));
                continue;
            }
            let (a, b) = (State(left_mask, i), State(right_mask, j));
            let (left, right) = (self.cell(a).unwrap(), self.cell(b).unwrap());
            let price = &current + &self.cards.cache[&m];
            if let (Some(l), Some(r)) = (&left.plan, &right.plan) {
                debug_assert!(price >= self.cell(key).unwrap().lower);
                let plan = JoinTree::Join(Box::new(l.clone()), Box::new(r.clone()));
                *self.slot(key) = Some(Cell::new(price, Some(plan)));
                return Ok(());
            }
            let child = [a, b]
                .into_iter()
                .filter(|&s| self.cell(s).unwrap().plan.is_none())
                .max_by_key(|s| (s.1 == One, s.0.count_ones()))
                .unwrap();
            let child_cap = &remaining
                - if child == a {
                    &right.lower
                } else {
                    &left.lower
                };
            if a.1 == Leaf {
                self.try_envelope(key, &current, &queue)?;
            }
            let cell = self.slot(key).as_mut().unwrap();
            if cell.lower < price {
                cell.lower = price;
            }
            queue.cuts.push(Reverse((current, left_mask)));
            if expanded {
                cell.queue = Some(queue);
                return Ok(());
            }
            self.step(child, &child_cap)?;
            expanded = true;
        }
    }

    fn solve(
        &mut self,
        upper: &BigUint,
        best: &mut Option<(BigUint, JoinTree)>,
        limit: usize,
    ) -> Result<bool, Stop> {
        let root = self.cards.case.graph.full;
        self.activate(root)?;
        loop {
            check(self.cards.deadline)?;
            let (key, cell) = CLASSES
                .into_iter()
                .map(|k| State(root, k))
                .filter_map(|s| self.cell(s).map(|c| (s, c)))
                .min_by_key(|(_, c)| &c.lower)
                .expect("a tree admits a linear plan");
            if cell.lower >= *best.as_ref().map_or(upper, |(x, _)| x) {
                return Ok(true);
            }
            if self.stats.steps == limit {
                return Ok(false);
            }
            self.step(key, best.as_ref().map_or(upper, |(x, _)| x))?;
            self.stats.steps += 1;
            if let Some(cell) = self.cell(key) {
                if let Some(plan) = &cell.plan {
                    if cell.lower < *best.as_ref().map_or(upper, |(x, _)| x) {
                        *best = Some((cell.lower.clone(), plan.clone()));
                    }
                }
            }
        }
    }
}

fn eligible(tree: &FactorizedTreeData) -> bool {
    tree.floor.as_ref().is_none_or(|f| f.numerator.is_zero())
        && tree.raw_bases.iter().all(|b| !b.numerator.is_zero())
        && tree
            .rooting
            .parent_edge
            .iter()
            .all(|e| !e.numerator.is_zero())
}

pub(super) fn run<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    upper: &BigUint,
    parent: &SearchDeadline,
) -> Result<Option<Outcome>, String> {
    // Wider native masks can now reach a proof in hundreds of refinements
    // before exhausting the label budget. Keep the small-tree slice short.
    let wide = case.graph.n > 64;
    let (slice_ms, fraction, steps) = if wide {
        (MAX_SLICE_MS, 3, STEP_LIMIT)
    } else {
        (40, 8, 256)
    };
    let budget = match parent.remaining_ms() {
        Some(remaining) if remaining < 80 => return Ok(None),
        Some(remaining) => (remaining / fraction).min(slice_ms),
        None => slice_ms,
    };
    let Some(tree) = case
        .factorized_tree()
        .filter(|t| t.floor_free_mask == case.graph.full && eligible(t))
    else {
        return Ok(None);
    };
    let deadline = parent.slice(budget);
    let start = Instant::now();
    let mut search = Search::new(case, tree, &deadline);
    let mut best = None;
    let inside = search.startup(SETTLEMENT_LIMIT);
    search.stats.inside_ns = start.elapsed().as_nanos();
    let settled = inside.is_ok();
    let result = inside.and_then(|()| search.solve(upper, &mut best, steps));
    let complete = match result {
        Ok(proved) => proved && !deadline.reached_now(),
        Err(Stop::Yield) => false,
        Err(Stop::Input(message)) => return Err(message),
    };
    let fallback = (settled && !complete).then(|| Bounds::collect(&search));
    if let Some((cost, plan)) = search.partial_linear {
        if cost < *best.as_ref().map_or(upper, |(x, _)| x) {
            best = Some((cost, plan));
        }
    }
    search.stats.complete = complete;
    search.stats.oracle_reads = search.cards.cache.len() as u64;
    search.stats.envelopes = search.peels.len();
    search.stats.active_masks = search.rows.len();
    search.stats.elapsed_ns = start.elapsed().as_nanos();
    Ok(Some(Outcome {
        best,
        complete,
        stats: search.stats,
        fallback,
    }))
}

#[cfg(test)]
mod tests {
    use super::super::{
        bushy_ikkbz::ikkbz_order_from_root_in,
        cardinality::FactorizedOracle,
        dpccp::run_dpccp,
        model::{validate_plan, Rational},
    };
    use super::*;

    type Case = PreparedCase<FactorizedOracle>;

    fn fixture(
        edges: &[[usize; 2]],
        bases: &[&str],
        factors: &[&str],
        floor: Option<&str>,
    ) -> Case {
        let parse = |s: &&str| Rational::parse(s).unwrap();
        PreparedCase::from_factorized_rationals(
            "startup".into(),
            bases.len(),
            edges,
            bases.iter().map(parse).collect(),
            factors.iter().map(parse).collect(),
            floor.as_ref().map(parse),
        )
        .unwrap()
    }

    type Row = [Option<BigUint>; 4];

    // Independent subset DP. Count literal leaf-leaf joins, with a saturated
    // last column, and enumerate arbitrary bipartitions (not rooted edge sides).
    fn oracle(case: &Case) -> Vec<Row> {
        let full = usize::try_from(case.graph.full).unwrap();
        let mut table: Vec<Row> = vec![Default::default(); full + 1];
        for m in 1..=full {
            if m.is_power_of_two() {
                table[m][0] = Some(BigUint::ZERO);
                continue;
            }
            if !case.graph.connected(m as Mask) {
                continue;
            }
            let p = case.card(m as Mask).unwrap();
            let mut row: Row = Default::default();
            let mut a = (m - 1) & m;
            while a > (m ^ a) {
                let b = m ^ a;
                for (i, x) in table[a].iter().enumerate() {
                    let Some(x) = x else {
                        continue;
                    };
                    for (j, y) in table[b].iter().enumerate() {
                        let Some(y) = y else {
                            continue;
                        };
                        let h = (i + j + usize::from(a.is_power_of_two() && b.is_power_of_two()))
                            .min(3);
                        let value = x + y + &p;
                        if row[h].as_ref().is_none_or(|old| value < *old) {
                            row[h] = Some(value);
                        }
                    }
                }
                a = (a - 1) & m;
            }
            table[m] = row;
        }
        table
    }

    fn verify(case: &Case, limit: usize) {
        let table = oracle(case);
        let root = case.graph.full;
        let expected = table.last().unwrap().iter().flatten().min().unwrap();
        let dp = run_dpccp(case, None, false, false, false).unwrap();
        assert_eq!(dp["value"], case.original_value(expected).to_string_exact());
        let deadline = SearchDeadline::new(Instant::now(), None);
        let tree = case.factorized_tree().unwrap();
        let mut search = Search::new(case, tree, &deadline);
        search.startup(limit).unwrap();
        let initial = Bounds::collect(&search);
        if case.graph.n >= 4 {
            let bounds = peel::envelope(tree, &mut search.cards, &search.exits, root).unwrap();
            for (i, bound) in bounds.iter().enumerate() {
                if let Some(opt) = &table.last().unwrap()[i + 2] {
                    assert!(bound.as_ref().is_some_and(|x| x <= opt));
                }
            }
        }
        let mut best = None;
        // Tight caps may leave saturated cuts and LD prices, but no witness
        // below the optimum. Raising the cap must reopen those labels.
        assert!(search.solve(expected, &mut best, 100_000).unwrap());
        assert!(best.is_none());
        // Require an attained root, not just rejection of a known tight cap.
        assert!(search
            .solve(&(expected + 1u32), &mut best, 100_000)
            .unwrap());
        let refined = Bounds::collect(&search);
        let mut terminal = super::super::terminal::Search::new(case, &initial, None, &deadline);
        let (price, plan) = best.unwrap();
        assert_eq!(&price, expected);
        assert_eq!(validate_plan(case, &plan).unwrap().scaled_cost, price);
        for (m, row) in table.iter().enumerate().skip(1) {
            let m = m as Mask;
            if m.is_power_of_two() || !case.graph.connected(m) {
                continue;
            }
            let p = case.card(m).unwrap();
            let opt = row.iter().flatten().min().unwrap();
            for bounds in [&initial, &refined] {
                for proper in [bounds.proper(m.count_ones()), bounds.active_proper(m)]
                    .into_iter()
                    .flatten()
                {
                    assert!(&p + proper <= *opt);
                }
                if let Some(multi) = row[2..].iter().flatten().min() {
                    if let Some(path) = &mut terminal {
                        assert!(!path.excludes(m, &p, &(multi + 1u32)));
                    }
                    assert!(!bounds.excludes_multi(m, &p, &(multi + 1u32)));
                }
            }
            for k in CLASSES {
                let i = k as usize;
                if let Some(opt) = &row[i] {
                    assert!(search.exits[i]
                        .price(m.count_ones(), &p)
                        .as_ref()
                        .is_some_and(|x| x <= opt));
                    if let Some(active) = search.rows.get(&m) {
                        let cell = active[i].as_ref().expect("feasible class");
                        assert!(cell.lower <= *opt);
                        if cell.plan.is_some() {
                            assert_eq!(cell.lower, *opt);
                        }
                    }
                }
            }
        }
        let reference = vertices(root)
            .map(|start| {
                let plan = linear_tree(&ikkbz_order_from_root_in(tree, root, start));
                validate_plan(case, &plan).unwrap().scaled_cost
            })
            .min()
            .unwrap();
        let linear = search.linear(root, &(&reference + 1u32)).unwrap();
        assert_eq!(linear.lower, reference);
        assert_eq!(Some(reference), table.last().unwrap()[1]);
        assert_eq!(
            validate_plan(case, &linear.plan.unwrap())
                .unwrap()
                .scaled_cost,
            linear.lower
        );
    }

    #[test]
    fn small_mixed_trees_match_dpccp_and_every_class_floor() {
        let mut seed = 0x5ca1_ab1e_1a2b_c3d4u64;
        let mut next = |limit: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % limit
        };
        let values = [
            "1/1000",
            "1/7",
            "1/2",
            "1",
            "11/10",
            "3",
            "100",
            "9007199254740993/9007199254740992",
        ];
        for n in 4..=14 {
            for trial in 0..10 {
                let edges: Vec<_> = (1..n)
                    .map(|u| {
                        [
                            u,
                            match trial {
                                0 => u - 1,
                                1 => usize::from(u > n / 2),
                                2 => (u - 1) / 2,
                                _ => next(u),
                            },
                        ]
                    })
                    .collect();
                let mut weight = || {
                    if trial == 2 {
                        "1"
                    } else {
                        values[next(values.len())]
                    }
                };
                let bases: Vec<_> = (0..n).map(|_| weight()).collect();
                let factors: Vec<_> = (1..n).map(|_| weight()).collect();
                verify(
                    &fixture(&edges, &bases, &factors, None),
                    [0, 1, 7, 30, SETTLEMENT_LIMIT][trial % 5],
                );
            }
        }
    }

    #[test]
    fn terminal_fork_uses_full_width_and_rejects_expired_proofs() {
        // The middle edge has one endpoint congruent to leaf 0 mod 32.
        // Losing it to a truncated filter falsely excludes the unique fork.
        let n = Mask::BITS as usize;
        let start = n - 33;
        let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let mut factors = vec!["1/10"; n - 1];
        factors[start + 1] = "1";
        let case = fixture(&edges, &vec!["10"; n], &factors, None);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut search = Search::new(&case, case.factorized_tree().unwrap(), &deadline);
        search.startup(0).unwrap();
        let bounds = Bounds::collect(&search);
        let mut path =
            super::super::terminal::Search::new(&case, &bounds, None, &deadline).unwrap();
        let mask: Mask = 15 << start;
        let root = case.card(mask).unwrap();
        let fork = &root + case.card(3 << start).unwrap() + case.card(12 << start).unwrap();
        assert!(path.excludes(mask, &root, &fork));
        assert!(!path.excludes(mask, &root, &(&fork + 1u32)));
        let mut expired =
            super::super::terminal::Search::new(&case, &bounds, None, &deadline.slice(0)).unwrap();
        assert!(!expired.excludes(mask, &root, &fork));
    }

    #[test]
    fn p3_exit_cannot_charge_the_root_twice() {
        let case = fixture(&[[0, 1], [1, 2]], &["1"; 3], &["1"; 2], None);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut search = Search::new(&case, case.factorized_tree().unwrap(), &deadline);
        search.startup(SETTLEMENT_LIMIT).unwrap();
        let exit = &search.exits[One as usize];
        assert_eq!((exit.settled_size, exit.child_cover), (2, 3));
        assert_eq!(exit.threshold, Some(2u32.into()));
        assert_eq!(exit.price(3, &1u32.into()), Some(2u32.into()));
        assert_eq!(exit.price(4, &1u32.into()), Some(3u32.into()));
        verify(&case, SETTLEMENT_LIMIT);
    }

    #[test]
    fn p5_nonadjacent_first_disjoint_pair_is_not_forced() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [3, 4]],
            &["1"; 5],
            &["1/2", "1/2", "1", "1/4"],
            None,
        );
        verify(&case, SETTLEMENT_LIMIT);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut search = Search::new(&case, case.factorized_tree().unwrap(), &deadline);
        search.startup(SETTLEMENT_LIMIT).unwrap();
        let key = State(case.graph.full, Two);
        search.activate(key.0).unwrap();
        while search.cell(key).unwrap().plan.is_none() {
            search.step(key, &case.scale).unwrap();
        }
        assert_eq!(
            case.original_value(&search.cell(key).unwrap().lower)
                .to_string_exact(),
            "15/16"
        );
    }

    #[test]
    fn saturated_minimum_is_not_a_witness_and_reopens_under_a_looser_cap() {
        let edges = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]];
        let case = fixture(&edges, &["1"; 6], &["2"; 5], None);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let mut search = Search::new(&case, case.factorized_tree().unwrap(), &deadline);
        search.startup(0).unwrap();
        let key = State(case.graph.full, Two);
        search.activate(key.0).unwrap();
        search.step(key, &41u32.into()).unwrap();
        let bound = search.cell(key).unwrap();
        assert_eq!(bound.lower, BigUint::from(41u32));
        assert!(bound.plan.is_none());
        for _ in 0..100 {
            if search.cell(key).unwrap().plan.is_some() {
                break;
            }
            search.step(key, &45u32.into()).unwrap();
        }
        let exact = search.cell(key).unwrap();
        assert_eq!(exact.lower, BigUint::from(44u32));
        assert_eq!(
            validate_plan(&case, exact.plan.as_ref().unwrap())
                .unwrap()
                .scaled_cost,
            exact.lower
        );
    }

    #[test]
    fn reject_floors_zeros_and_expired_slices() {
        let edges = [[0, 1], [0, 2], [0, 3]];
        for case in [
            fixture(&edges, &["1"; 4], &["1"; 3], Some("1/10")),
            fixture(&edges, &["0", "1", "1", "1"], &["1"; 3], None),
            fixture(&edges, &["1"; 4], &["1", "0", "1"], None),
        ] {
            assert!(!eligible(case.factorized_tree().unwrap()));
        }
        let case = fixture(&edges, &["1"; 4], &["1"; 3], Some("0"));
        let deadline = SearchDeadline::new(Instant::now(), None);
        let expired = deadline.slice(0);
        let tree = case.factorized_tree().unwrap();
        assert!(eligible(tree));
        let cap = BigUint::from(4u32);
        assert!(run(&case, &cap, &deadline.slice(79)).unwrap().is_none());
        let mut search = Search::new(&case, tree, &deadline);
        search.startup(SETTLEMENT_LIMIT).unwrap();
        let mut best = None;
        assert!(!search.solve(&cap, &mut best, 0).unwrap());
        search.cards.deadline = &expired;
        assert!(matches!(
            search.solve(&cap, &mut best, 10),
            Err(Stop::Yield)
        ));
        assert!(matches!(
            search.splits(State(15, Two), &cap),
            Err(Stop::Yield)
        ));
        assert!(matches!(search.linear(15, &cap), Err(Stop::Yield)));
        assert!(matches!(
            Search::new(&case, tree, &expired).startup(SETTLEMENT_LIMIT),
            Err(Stop::Yield)
        ));
        assert!(best.is_none());
    }

    #[test]
    fn interrupted_scans_publish_only_completed_witnesses() {
        let case = fixture(&[[0, 1], [1, 2], [2, 3]], &["1"; 4], &["2", "2", "2"], None);
        let deadline = SearchDeadline::new(Instant::now(), None);
        let tree = case.factorized_tree().unwrap();
        let mut search = Search::new(&case, tree, &deadline);
        search.startup(0).unwrap();
        let cap = BigUint::from(100u32);
        let mut best = None;
        assert!(!search.solve(&cap, &mut best, 1).unwrap());
        let (cost, plan) = best.as_ref().unwrap();
        assert_eq!(*cost, validate_plan(&case, plan).unwrap().scaled_cost);
        // Allow one further card, not enough to build the complete split heap.
        search.cards.labels = 1;
        assert!(matches!(
            search.solve(&cap, &mut best, 10),
            Err(Stop::Yield)
        ));
        let bounds = Bounds::collect(&search);
        assert!(!bounds.excludes_multi(case.graph.full, &8u32.into(), &13u32.into()));
        assert_eq!(best.unwrap().0, BigUint::from(14u32));
        let mut interrupted = Search::new(&case, tree, &deadline);
        interrupted.cards.labels = 4;
        assert!(matches!(
            interrupted.startup(SETTLEMENT_LIMIT),
            Err(Stop::Yield)
        ));
        assert!(interrupted.rows.is_empty());
    }

    wide_test! {
        #[test]
        fn caterpillar_trace() {
            // Frozen ood-caterpillar-n70-pkfk-contracting-3 (T5). The oracle
            // witness is an independently priced left-deep order.
            let edges = [
                [0, 1], [0, 41], [0, 46], [0, 50], [0, 54], [0, 59], [1, 2], [1, 47],
                [1, 62], [2, 3], [2, 43], [3, 4], [3, 45], [4, 5], [4, 66], [5, 6],
                [5, 31], [5, 34], [5, 48], [5, 60], [6, 7], [7, 8], [7, 32], [7, 65],
                [7, 67], [8, 9], [8, 69], [9, 10], [9, 61], [10, 11], [10, 39], [10, 57],
                [11, 12], [11, 35], [12, 13], [12, 33], [13, 14], [13, 29], [14, 15], [14, 52],
                [15, 16], [15, 42], [15, 53], [16, 17], [16, 36], [16, 58], [17, 18], [17, 68],
                [18, 19], [18, 55], [18, 64], [19, 20], [20, 21], [20, 63], [21, 22], [21, 38],
                [21, 56], [22, 23], [22, 30], [23, 24], [23, 37], [23, 44], [24, 25], [25, 26],
                [26, 27], [26, 28], [26, 49], [26, 51], [27, 40],
            ];
            let bases = [
                "81872", "606704", "2957", "30147", "823395", "95888", "1207", "4071", "96301",
                "171834", "87997", "4332", "3301", "110343", "10269", "413802", "3557", "553570",
                "679175", "106286", "43454", "3222", "1649", "1102", "185454", "43997", "1050",
                "135445", "3635", "37219", "544463", "1074", "46869", "290306", "1768", "1366",
                "81916", "650267", "448452", "219101", "19375", "31885", "2360", "3092", "20327",
                "243665", "185805", "4059", "204579", "13745", "2472", "1161", "10134", "3363",
                "270043", "176563", "363222", "7218", "44664", "19158", "21736", "29293", "3629",
                "334653", "5295", "541899", "1757", "16559", "3783", "29472",
            ];
            let factors = [
                "6210941/303352000000", "23089/1204000000", "23089/1548375000",
                "1223717/40936000000", "9859003/270043000000", "23089/952000000",
                "531047/75838000000", "623403/121340800000", "2609057/303352000000",
                "2516701/7536750000", "11521411/3092000000", "1223717/164679000000",
                "207801/24366500000", "161623/48435000000", "253979/137232500000",
                "3855863/47944000000", "2147277/95888000000", "161623/9588800000",
                "531047/25572375000", "300157/7376000000", "438691/814200000",
                "11475233/96301000000", "3440261/23434500000", "300157/108379800000",
                "9674291/8279500000", "5010313/42958500000", "207801/1504703125",
                "1131361/21479250000", "23089/2643600000", "11059631/87997000000",
                "2331989/219101000000", "253979/6769000000", "7365391/4332000000",
                "531047/1444000000", "7180679/55171500000", "161623/6311000000",
                "2054921/36781000000", "7457747/55171500000", "2101099/413802000000",
                "253979/427875000", "69267/15326000000", "18263399/413802000000",
                "23089/5172525000", "69267/22142800000", "4779423/40958000000",
                "69267/1861000000", "900471/339587500000", "1546963/276785000000",
                "1639319/679175000000", "2793769/679175000000", "900471/339587500000",
                "2239633/21257200000", "69267/339484375", "111247/15211500000",
                "8288951/1611000000", "161623/24914000000", "23089/1187000000",
                "23089/25765625", "6857433/544463000000", "1546963/61818000000",
                "854293/325133500000", "10366961/20327000000", "2101099/185454000000",
                "1777853/8799400000", "392513/27089000000", "3624973/3635000000",
                "161623/429531250", "946649/290250000", "207801/16930625000",
            ];
            let case = fixture(&edges, &bases, &factors, None);
            let reference = linear_tree(&[
                5, 31, 34, 6, 4, 66, 3, 2, 1, 47, 62, 0, 50, 59, 41, 60, 7, 8,
                9, 61, 10, 57, 11, 35, 12, 13, 14, 15, 53, 16, 42, 17, 68, 18, 64, 19,
                55, 20, 21, 22, 23, 24, 25, 26, 27, 40, 65, 58, 37, 45, 39, 63, 46, 38,
                28, 51, 69, 48, 29, 49, 52, 30, 32, 56, 33, 36, 54, 44, 43, 67,
            ]);
            let expected = validate_plan(&case, &reference).unwrap().scaled_cost;
            let deadline = SearchDeadline::new(Instant::now(), None);
            let mut search = Search::new(&case, case.factorized_tree().unwrap(), &deadline);
            search.startup(SETTLEMENT_LIMIT).unwrap();
            assert_eq!(search.stats.settled, [44, 44, 43]);
            let mut best = None;
            assert!(search.solve(&(&expected + 1u32), &mut best, STEP_LIMIT).unwrap());
            let (price, plan) = best.unwrap();
            assert_eq!(price, expected);
            assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, price);
            assert_eq!(search.stats.steps, 5);
        }
    }
}

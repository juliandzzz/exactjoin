use std::cmp::Ordering;

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::Zero;

use super::cardinality::FactorizedTreeData;
use super::model::{full_mask, Graph, Mask, Rational};

pub(crate) type DirectedMultipliers = [Vec<(usize, Rational)>];

/// (T,C) = (t/d,c/d): the multiplier and the bill of an append sequence
/// per unit of incoming cardinality. A shared denominator avoids reducing
/// two large fractions at each merge.
#[derive(Clone)]
pub(super) struct Measure {
    t: BigUint,
    c: BigUint,
    d: BigUint,
}

impl Measure {
    pub(super) fn single(q: &Rational) -> Self {
        Self {
            t: q.numerator.clone(),
            c: q.numerator.clone(),
            d: q.denominator.clone(),
        }
    }

    pub(super) fn start(base: &Rational) -> Self {
        Self {
            t: base.numerator.clone(),
            c: BigUint::ZERO,
            d: base.denominator.clone(),
        }
    }

    pub(super) fn append(&mut self, rhs: &Self) {
        self.c *= &rhs.d;
        self.c += &self.t * &rhs.c;
        self.t *= &rhs.t;
        self.d *= &rhs.d;
    }

    pub(super) fn charge(&self, scaled: &BigUint) -> BigUint {
        let (cost, remainder) = (&self.c * scaled).div_rem(&self.d);
        assert!(remainder.is_zero(), "prefix charges share the oracle scale");
        cost
    }

    fn delta(&self) -> (bool, BigUint) {
        if self.t < self.d {
            (true, &self.d - &self.t)
        } else {
            (false, &self.t - &self.d)
        }
    }

    pub(super) fn rank_cmp(&self, rhs: &Self) -> Ordering {
        compare(&self.delta(), &self.c, &rhs.delta(), &rhs.c)
    }
}

// Rank is (t-d)/c. A zero bill has rank -infinity, including on zero products.
fn compare(a: &(bool, BigUint), ca: &BigUint, b: &(bool, BigUint), cb: &BigUint) -> Ordering {
    if ca.is_zero() || cb.is_zero() {
        return cb.is_zero().cmp(&ca.is_zero());
    }
    b.0.cmp(&a.0).then_with(|| {
        let cmp = (&a.1 * cb).cmp(&(&b.1 * ca));
        if a.0 {
            cmp.reverse()
        } else {
            cmp
        }
    })
}

pub(crate) struct IkkbzBlock {
    head: FlatBlock,
    children: Vec<IkkbzBlock>,
}

/// Indivisible block with cached signed rank numerator for repeated comparisons.
#[derive(Clone)]
pub(crate) struct FlatBlock {
    pub(super) measure: Measure,
    delta: (bool, BigUint),
    pub(crate) verts: Vec<usize>,
}

impl FlatBlock {
    pub(super) fn single(v: usize, q: &Rational) -> Self {
        let measure = Measure::single(q);
        Self {
            delta: measure.delta(),
            measure,
            verts: vec![v],
        }
    }

    pub(super) fn rank_cmp(&self, rhs: &Self) -> Ordering {
        compare(&self.delta, &self.measure.c, &rhs.delta, &rhs.measure.c)
    }

    pub(super) fn append(&mut self, next: &Self) {
        self.measure.append(&next.measure);
        self.delta = self.measure.delta();
        self.verts.extend_from_slice(&next.verts);
    }
}

fn find_min_rank_index<const STABLE: bool>(pool: &[IkkbzBlock]) -> usize {
    let mut best = 0;
    for i in 1..pool.len() {
        let a = &pool[best];
        let b = &pool[i];
        let cmp = a.head.rank_cmp(&b.head);
        if cmp.is_gt() || (STABLE && cmp.is_eq() && b.head.verts[0] < a.head.verts[0]) {
            best = i;
        }
    }
    best
}

pub(crate) fn normalize_subtree_stable(
    adj_q: &DirectedMultipliers,
    allowed_mask: Mask,
    parent: usize,
    u: usize,
    q_u: &Rational,
) -> IkkbzBlock {
    normalize_subtree::<true>(adj_q, allowed_mask, parent, u, q_u, &mut |_| None)
}

fn normalize_subtree<const STABLE: bool>(
    adj_q: &DirectedMultipliers,
    allowed_mask: Mask,
    parent: usize,
    u: usize,
    q_u: &Rational,
    extra: &mut impl FnMut(usize) -> Option<IkkbzBlock>,
) -> IkkbzBlock {
    let pool = normalized_children::<STABLE>(adj_q, allowed_mask, parent, u, extra);
    normalize_block::<STABLE>(u, q_u, pool)
}

fn normalized_children<const STABLE: bool>(
    adj_q: &DirectedMultipliers,
    allowed_mask: Mask,
    parent: usize,
    u: usize,
    extra: &mut impl FnMut(usize) -> Option<IkkbzBlock>,
) -> Vec<IkkbzBlock> {
    let mut pool = Vec::new();
    for (v, q_v) in &adj_q[u] {
        let v = *v;
        if v != parent && (allowed_mask & (Mask::from(1u8) << v)) != 0 {
            pool.push(normalize_subtree::<STABLE>(
                adj_q,
                allowed_mask,
                u,
                v,
                q_v,
                extra,
            ));
        }
    }
    pool.extend(extra(u));
    pool
}

pub(crate) fn normalize_block_stable(
    u: usize,
    q_u: &Rational,
    pool: Vec<IkkbzBlock>,
) -> IkkbzBlock {
    normalize_block::<true>(u, q_u, pool)
}

fn normalize_block<const STABLE: bool>(
    u: usize,
    q_u: &Rational,
    mut pool: Vec<IkkbzBlock>,
) -> IkkbzBlock {
    let mut head = FlatBlock::single(u, q_u);
    while !pool.is_empty() {
        let best_i = find_min_rank_index::<STABLE>(&pool);
        if pool[best_i].head.rank_cmp(&head).is_gt() {
            break;
        }
        let block = pool.swap_remove(best_i);
        head.append(&block.head);
        pool.extend(block.children);
    }
    IkkbzBlock {
        head,
        children: pool,
    }
}

fn flatten_blocks<const STABLE: bool>(mut pool: Vec<IkkbzBlock>) -> Vec<FlatBlock> {
    let mut chain = Vec::new();
    while !pool.is_empty() {
        let best_i = find_min_rank_index::<STABLE>(&pool);
        let blk = pool.swap_remove(best_i);
        chain.push(blk.head);
        pool.extend(blk.children);
    }
    chain
}

/// Schedule singleton appends after an existing cherry, optionally with one extra child block.
pub(crate) fn ikkbz_order_from_cherry_in(
    adj_q: &DirectedMultipliers,
    support: Mask,
    cherry: Mask,
    mut extra: Option<(usize, IkkbzBlock)>,
) -> Vec<usize> {
    let a = cherry.trailing_zeros() as usize;
    let b = (cherry & (cherry - 1)).trailing_zeros() as usize;
    let mut take_extra = |u| {
        if extra.as_ref().is_some_and(|(anchor, _)| *anchor == u) {
            extra.take().map(|(_, block)| block)
        } else {
            None
        }
    };
    let mut pool = normalized_children::<true>(adj_q, support & !cherry, b, a, &mut take_extra);
    pool.extend(normalized_children::<true>(
        adj_q,
        support & !cherry,
        a,
        b,
        &mut take_extra,
    ));
    debug_assert!(extra.is_none());
    flatten_blocks::<true>(pool)
        .into_iter()
        .flat_map(|block| block.verts)
        .collect()
}

/// Compute the exact IKKBZ left-deep vertex ordering starting from `root` on `support`.
pub(crate) fn ikkbz_order_from_root_in(
    tree: &FactorizedTreeData,
    support: Mask,
    root: usize,
) -> Vec<usize> {
    let mut pool = Vec::with_capacity(tree.adj_q[root].len());
    for (v, q_v) in &tree.adj_q[root] {
        if support & (Mask::from(1u8) << *v) != 0 {
            pool.push(normalize_subtree::<false>(
                &tree.adj_q,
                support,
                root,
                *v,
                q_v,
                &mut |_| None,
            ));
        }
    }
    let chain = flatten_blocks::<false>(pool);
    let mut seq = Vec::with_capacity(support.count_ones() as usize);
    seq.push(root);
    for blk in chain {
        seq.extend(blk.verts);
    }
    seq
}

/// Compute the exact IKKBZ left-deep vertex ordering starting from `root` on the full tree.
pub(crate) fn ikkbz_order_from_root(tree: &FactorizedTreeData, root: usize) -> Vec<usize> {
    ikkbz_order_from_root_in(tree, full_mask(tree.n), root)
}

/// Active core decomposition of a connected tree support `support` under strict budget `rem_budget`.
pub(crate) struct ActiveCore {
    pub(crate) core_mask: Mask,
    pub(crate) min_heavy_edge: Option<BigUint>,
}

pub(crate) fn compute_active_core<'a>(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
    cherries: &[(Mask, usize)],
    cherry_card: impl Fn(usize) -> &'a BigUint,
    rem_budget: &BigUint,
) -> Option<ActiveCore> {
    let mut cheap_verts: Mask = 0;
    for &(pair_mask, cid) in cherries {
        if pair_mask & support != pair_mask {
            continue;
        }
        if cherry_card(cid) < rem_budget {
            cheap_verts |= pair_mask;
        } else {
            break;
        }
    }
    if cheap_verts == 0 {
        return None;
    }
    let mut core = support;
    loop {
        let mut peeled: Mask = 0;
        let mut rem = core & !cheap_verts;
        while rem != 0 {
            let bit = rem & rem.wrapping_neg();
            rem ^= bit;
            let v = bit.trailing_zeros() as usize;
            if (graph.adjacency[v] & core).count_ones() <= 1 {
                peeled |= bit;
            }
        }
        if peeled == 0 {
            break;
        }
        core ^= peeled;
    }
    let mut unsafe_anchors = core & !tree.floor_free_mask;
    while unsafe_anchors != 0 {
        let bit = unsafe_anchors & unsafe_anchors.wrapping_neg();
        unsafe_anchors ^= bit;
        let anchor = bit.trailing_zeros() as usize;
        let heavy_nbs = graph.adjacency[anchor] & support & !core;
        if heavy_nbs != 0 {
            let mut stack = heavy_nbs;
            core |= heavy_nbs;
            while stack != 0 {
                let b = stack & stack.wrapping_neg();
                stack ^= b;
                let u = b.trailing_zeros() as usize;
                let next = graph.adjacency[u] & support & !core;
                core |= next;
                stack |= next;
            }
        }
    }
    if core == support {
        return Some(ActiveCore {
            core_mask: core,
            min_heavy_edge: None,
        });
    }
    let mut min_heavy_edge = None;
    for &(pair_mask, cid) in cherries {
        if pair_mask & support == pair_mask && pair_mask & core != pair_mask {
            min_heavy_edge = Some(cherry_card(cid).clone());
            break;
        }
    }
    Some(ActiveCore {
        core_mask: core,
        min_heavy_edge,
    })
}

/// Enumerate the `|core| - 1` legal tree cuts of `support` that split an edge inside `core_mask`.
pub(crate) fn core_edge_cuts(graph: &Graph, support: Mask, core_mask: Mask) -> Vec<(Mask, Mask)> {
    let anchor = core_mask & core_mask.wrapping_neg();
    let mut cuts = Vec::with_capacity(core_mask.count_ones().saturating_sub(1) as usize);
    fn dfs(
        graph: &Graph,
        support: Mask,
        core_mask: Mask,
        at: Mask,
        parent: Mask,
        cuts: &mut Vec<(Mask, Mask)>,
    ) -> Mask {
        let mut sub = at;
        let mut nbs = graph.adjacency[at.trailing_zeros() as usize] & support & !parent;
        while nbs != 0 {
            let bit = nbs & nbs.wrapping_neg();
            nbs ^= bit;
            sub |= dfs(graph, support, core_mask, bit, at, cuts);
        }
        if parent != 0 && (at & core_mask != 0) && (parent & core_mask != 0) {
            cuts.push((support ^ sub, sub));
        }
        sub
    }
    dfs(graph, support, core_mask, anchor, 0, &mut cuts);
    cuts
}

/// Exact bitmask of the heavy forest hanging off anchor `anchor` inside `support \ core_mask`.
#[inline]
pub(crate) fn anchor_heavy_mask(
    graph: &Graph,
    support: Mask,
    core_mask: Mask,
    anchor: usize,
) -> Mask {
    let heavy_pool = support & !core_mask;
    let starts = graph.adjacency[anchor] & heavy_pool;
    if starts == 0 {
        return 0;
    }
    let mut found = starts;
    let mut stack = starts;
    while stack != 0 {
        let bit = stack & stack.wrapping_neg();
        stack ^= bit;
        let u = bit.trailing_zeros() as usize;
        let next = graph.adjacency[u] & heavy_pool & !found;
        found |= next;
        stack |= next;
    }
    found
}

/// Canonical rank-tie order for prefix enumeration and the augmented cherry scheduler.
pub(crate) fn chain_for_anchor_stable(
    adj_q: &DirectedMultipliers,
    anchor: usize,
    heavy_mask: Mask,
) -> Vec<FlatBlock> {
    chain_for_anchor_with::<true>(adj_q, anchor, heavy_mask)
}

/// Normalize the pendant forests at one anchor into an ascending-rank chain.
pub(crate) fn chain_for_anchor(
    tree: &FactorizedTreeData,
    anchor: usize,
    heavy_mask: Mask,
) -> Vec<FlatBlock> {
    chain_for_anchor_with::<false>(&tree.adj_q, anchor, heavy_mask)
}

fn chain_for_anchor_with<const STABLE: bool>(
    adj_q: &DirectedMultipliers,
    anchor: usize,
    heavy_mask: Mask,
) -> Vec<FlatBlock> {
    if heavy_mask == 0 {
        return Vec::new();
    }
    let mut pool = Vec::new();
    for (v, q_v) in &adj_q[anchor] {
        let v = *v;
        if (heavy_mask & (Mask::from(1u8) << v)) != 0 {
            pool.push(normalize_subtree::<STABLE>(
                adj_q,
                heavy_mask,
                anchor,
                v,
                q_v,
                &mut |_| None,
            ));
        }
    }
    flatten_blocks::<STABLE>(pool)
}

/// Merge cached chains and price the entire schedule from its initial cherry.
pub(super) fn merge_chains(
    a: &[FlatBlock],
    b: &[FlatBlock],
    total_verts: usize,
    cherry: &BigUint,
) -> (Vec<usize>, BigUint) {
    let mut order = Vec::with_capacity(total_verts);
    let mut schedule = Measure::single(&Rational::one());
    let (mut a, mut b) = (a.iter().peekable(), b.iter().peekable());
    while let (Some(left), Some(right)) = (a.peek(), b.peek()) {
        let block = if left.rank_cmp(right).is_le() {
            a.next()
        } else {
            b.next()
        }
        .unwrap();
        schedule.append(&block.measure);
        order.extend_from_slice(&block.verts);
    }
    for block in a.chain(b) {
        schedule.append(&block.measure);
        order.extend_from_slice(&block.verts);
    }
    (order, schedule.charge(cherry))
}

/// Pure bitmask version of `expanding_kernel`: iteratively strips expanding leaves (`q_{v->p} >= 1`)
/// with zero `BigUint` arithmetic.
pub(crate) fn expanding_kernel_mask(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
) -> Mask {
    let mut cur = support;
    let mut size = cur.count_ones();
    while size > 2 {
        let mut peeled: Mask = 0;
        let mut rem = cur;
        while rem != 0 {
            let bit = rem & rem.wrapping_neg();
            rem ^= bit;
            let v = bit.trailing_zeros() as usize;
            let nb = graph.adjacency[v] & cur;
            if nb != 0 && (nb & (nb - 1)) == 0 && (tree.expanding_to[v] & nb) != 0 {
                peeled |= bit;
                size -= 1;
                if size <= 2 {
                    break;
                }
            }
        }
        if peeled == 0 {
            break;
        }
        cur ^= peeled;
    }
    cur
}

/// Iteratively strip expanding leaves (`q_{v->p} >= 1`) from `support` until reaching the unique
/// confluent Expanding-Free Kernel `K_exp(support)` (stopping if `|cur| == 2`).
/// Also returns the sum of global edge lower bounds `lambda_V(e)` over stripped edges.
pub(crate) fn expanding_kernel(
    graph: &Graph,
    tree: &FactorizedTreeData,
    support: Mask,
) -> (Mask, BigUint) {
    let mut cur = support;
    let mut size = cur.count_ones();
    let mut stripped_lam = BigUint::ZERO;
    while size > 2 {
        let mut peeled: Mask = 0;
        let mut rem = cur;
        while rem != 0 {
            let bit = rem & rem.wrapping_neg();
            rem ^= bit;
            let v = bit.trailing_zeros() as usize;
            let nb = graph.adjacency[v] & cur;
            if nb != 0 && (nb & (nb - 1)) == 0 && (tree.expanding_to[v] & nb) != 0 {
                let p = nb.trailing_zeros() as usize;
                for (u, lam) in &tree.adj_lam[v] {
                    if *u == p {
                        stripped_lam += lam;
                        break;
                    }
                }
                peeled |= bit;
                size -= 1;
                if size <= 2 {
                    break;
                }
            }
        }
        if peeled == 0 {
            break;
        }
        cur ^= peeled;
    }
    (cur, stripped_lam)
}

/// Minimum sum of two disjoint edge weights, or `None` if the matching number is <= 1.
/// Edges must be in nondecreasing cardinality order.
pub(crate) fn min_disjoint_cherry_pair<'a>(
    support: Mask,
    cherries: &[(Mask, usize)],
    cherry_card: impl Fn(usize) -> &'a BigUint,
) -> Option<BigUint> {
    let mut edges = cherries.iter().copied().filter(|(e, _)| e & support == *e);
    let (first, cid) = edges.next()?;
    let u = first & first.wrapping_neg();
    let mut around = [[None; 2]; 2];
    let mut best = None;
    for (e, id) in edges {
        if e & first == 0 {
            if best.is_none() {
                best = Some(cherry_card(cid) + cherry_card(id));
            }
        } else {
            let group = &mut around[usize::from(e & u == 0)];
            if let Some(slot) = group.iter_mut().find(|slot| slot.is_none()) {
                *slot = Some((e, id));
            }
        }
        if best.is_some() && around.iter().all(|g| g[1].is_some()) {
            break;
        }
    }
    // A competing pair must touch opposite ends of `first`; at most one third
    // endpoint can collide, so the cheapest two edges per end suffice.
    for &(a, i) in around[0].iter().flatten() {
        for &(b, j) in around[1].iter().flatten() {
            if a & b == 0 {
                let sum = cherry_card(i) + cherry_card(j);
                if best.as_ref().is_none_or(|old| sum < *old) {
                    best = Some(sum);
                }
            }
        }
    }
    best
}

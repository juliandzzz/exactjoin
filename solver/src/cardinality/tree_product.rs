use super::super::model::{full_mask, rat_mul as rat_mul_reduced, Mask, Rational};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::cmp::Ordering;

const BLOCK_WIDTH: usize = 4;
const BLOCK_MASK: Mask = (1 << BLOCK_WIDTH) - 1;

#[derive(Debug)]
pub(crate) struct TreeRooting {
    pub(crate) parent: Vec<usize>,
    pub(crate) parent_edge: Vec<Rational>,
    pub(crate) order: Vec<usize>,
    below: Vec<Mask>,
}

impl TreeRooting {
    fn new(adj: &[Vec<(usize, Rational)>]) -> Self {
        let n = adj.len();
        let mut parent = vec![0; n];
        let mut parent_edge = vec![Rational::one(); n];
        let mut order = Vec::with_capacity(n);
        order.push(0);
        for i in 0..n {
            let u = order[i];
            for (v, edge) in &adj[u] {
                if *v != parent[u] {
                    parent[*v] = u;
                    parent_edge[*v] = edge.clone();
                    order.push(*v);
                }
            }
        }
        let mut below: Vec<Mask> = (0..n).map(|v| 1 << v).collect();
        for &v in order[1..].iter().rev() {
            let side = below[v];
            below[parent[v]] |= side;
        }
        Self {
            parent,
            parent_edge,
            order,
            below,
        }
    }

    /// On a connected support, the unique path to u stays inside the support.
    pub(crate) fn side(&self, support: Mask, u: usize, v: usize) -> Mask {
        if self.parent[u] == v {
            support & self.below[u]
        } else {
            debug_assert_eq!(self.parent[v], u);
            support & !self.below[v]
        }
    }
}

#[derive(Debug)]
pub(crate) struct FactorizedTreeData {
    pub(crate) n: usize,
    pub(crate) rooting: TreeRooting,
    pub(crate) raw_bases: Vec<Rational>,
    pub(crate) floor: Option<Rational>,
    /// Directed adjacency `(v, q_v)` where `q_v = b_v * f_{u,v}`.
    pub(crate) adj_q: Vec<Vec<(usize, Rational)>>,
    pub(crate) floor_free_mask: Mask,
    /// Bit `p` is set in `expanding_to[v]` iff `{v, p} in E` and `q_{v->p} = b_v * f_{v,p} >= 1`.
    pub(crate) expanding_to: Vec<Mask>,
    /// Symmetric adjacency storing scaled exact global edge lower bound `scale * lambda_V({u, v})`.
    pub(crate) adj_lam: Vec<Vec<(usize, BigUint)>>,
    pub(crate) log_bases: Vec<f64>,
    pub(crate) log_parent_edge: Vec<f64>,
    pub(crate) children_mask: Vec<Mask>,
    pub(crate) log_floor: Option<f64>,
}

#[derive(Debug)]
pub(super) struct TreeProduct {
    blocks: Vec<Box<[BlockEntry]>>,
    star_order: Option<(usize, Vec<usize>)>,
    tree_data: FactorizedTreeData,
}

impl TreeProduct {
    // The caller has validated a connected simple graph with n - 1 edges.
    pub(super) fn new(
        bases: Vec<Rational>,
        edges: Vec<([usize; 2], Rational)>,
        floor: Option<&Rational>,
    ) -> (Self, BigUint) {
        let n = bases.len();
        let mut adj: Vec<Vec<(usize, Rational)>> = vec![Vec::new(); n];
        for ([u, v], factor) in &edges {
            adj[*u].push((*v, factor.clone()));
            adj[*v].push((*u, factor.clone()));
        }
        let star_order = detect_star_order(&bases, &adj);
        let rooting = TreeRooting::new(&adj);
        let mut rooted = vec![None; n];
        for (rank, &v) in rooting.order.iter().enumerate().skip(1) {
            let child = rat_mul_reduced(&bases[v], &rooting.parent_edge[v]);
            rooted[v] = Some((rank, child));
        }
        let mut vertices: Vec<_> = bases
            .iter()
            .cloned()
            .zip(rooted)
            .map(|(base, rooted)| VertexProduct::new(base, rooted))
            .collect();
        let raw_scale: BigUint = vertices.iter().map(|vertex| &vertex.absent).product();
        let scale = if let Some(floor) = floor {
            let lift = &floor.denominator / raw_scale.gcd(&floor.denominator);
            vertices[0].lift(&lift);
            raw_scale * lift
        } else {
            raw_scale
        };
        let blocks = vertices.chunks(BLOCK_WIDTH).map(block_table).collect();
        let (floor_free_mask, adj_lam) = compute_tree_bounds(&bases, &adj, &rooting, floor, &scale);
        let adj_q: Vec<Vec<(usize, Rational)>> = adj
            .iter()
            .map(|neighbors| {
                neighbors
                    .iter()
                    .map(|(v, fe)| (*v, rat_mul_reduced(&bases[*v], fe)))
                    .collect()
            })
            .collect();
        let mut expanding_to: Vec<Mask> = vec![0; n];
        for (p, neighbors) in adj_q.iter().enumerate() {
            for (v, q_v) in neighbors {
                if q_v.numerator >= q_v.denominator {
                    expanding_to[*v] |= 1 << p;
                }
            }
        }
        let log_bases: Vec<f64> = bases.iter().map(ln_rational).collect();
        let mut log_parent_edge = vec![0.0f64; n];
        let mut children_mask: Vec<Mask> = vec![0; n];
        for &v in rooting.order.iter().skip(1) {
            log_parent_edge[v] = ln_rational(&rooting.parent_edge[v]);
            children_mask[rooting.parent[v]] |= (1 as Mask) << v;
        }
        let log_floor = floor.map(ln_rational);
        let tree_data = FactorizedTreeData {
            rooting,
            raw_bases: bases,
            floor: floor.cloned(),
            n,
            adj_q,
            floor_free_mask,
            expanding_to,
            adj_lam,
            log_bases,
            log_parent_edge,
            children_mask,
            log_floor,
        };
        (
            Self {
                blocks,
                star_order,
                tree_data,
            },
            scale,
        )
    }

    #[inline]
    pub(super) fn exact_star_leaf_order(&self) -> Option<(usize, &[usize])> {
        self.star_order
            .as_ref()
            .map(|(center, leaves)| (*center, leaves.as_slice()))
    }

    #[inline]
    pub(super) fn factorized_tree(&self) -> &FactorizedTreeData {
        &self.tree_data
    }

    // A connected support has exactly one top vertex: its minimum ancestor-first rank.
    pub(super) fn scaled_product(&self, mut support: Mask) -> BigUint {
        let mut result = BigUint::one();
        let mut top: Option<(&BigUint, &TopProduct)> = None;
        for block in &self.blocks {
            let entry = &block[(support & BLOCK_MASK) as usize];
            support >>= BLOCK_WIDTH;
            let factor = match (&entry.top, top) {
                (Some(next), None) => {
                    top = Some((&entry.no_top, next));
                    continue;
                }
                (Some(next), Some((previous_no_top, previous))) if next.rank < previous.rank => {
                    top = Some((&entry.no_top, next));
                    previous_no_top
                }
                _ => &entry.no_top,
            };
            if factor.is_zero() {
                return BigUint::zero();
            }
            if !factor.is_one() {
                result *= factor;
            }
        }
        let (_, top) = top.expect("nonempty support");
        result * &top.scaled
    }
}

fn ln_biguint(x: &BigUint) -> f64 {
    if x.is_zero() {
        return f64::NEG_INFINITY;
    }
    let bits = x.bits();
    if bits <= 53 {
        let val = x.iter_u64_digits().next().unwrap_or(0);
        return (val as f64).ln();
    }
    let shift = bits - 53;
    let shifted = x >> shift;
    let top = shifted.iter_u64_digits().next().unwrap_or(1);
    (top as f64).ln() + (shift as f64) * std::f64::consts::LN_2
}

fn ln_rational(r: &Rational) -> f64 {
    if r.numerator.is_zero() {
        return f64::NEG_INFINITY;
    }
    ln_biguint(&r.numerator) - ln_biguint(&r.denominator)
}

fn rat_ge(a: &Rational, b: &Rational) -> bool {
    &a.numerator * &b.denominator >= &b.numerator * &a.denominator
}

fn compute_tree_bounds(
    bases: &[Rational],
    adj: &[Vec<(usize, Rational)>],
    rooting: &TreeRooting,
    floor: Option<&Rational>,
    scale: &BigUint,
) -> (Mask, Vec<Vec<(usize, BigUint)>>) {
    let n = bases.len();
    let mut adj_lam: Vec<Vec<(usize, BigUint)>> = vec![Vec::new(); n];
    if n <= 1 {
        return (full_mask(n), adj_lam);
    }
    // Two-pass O(n) rerooting DP for exact directed minimum subtree multipliers.
    let TreeRooting {
        parent,
        parent_edge,
        order,
        ..
    } = rooting;
    let mut down = vec![Rational::one(); n];
    let mut down_no_edge = vec![Rational::one(); n];
    for &u in order.iter().rev() {
        if u == 0 {
            continue;
        }
        let mut no_edge = bases[u].clone();
        for (v, _) in &adj[u] {
            if *v == parent[u] {
                continue;
            }
            if down[*v].numerator < down[*v].denominator {
                no_edge = rat_mul_reduced(&no_edge, &down[*v]);
            }
        }
        down[u] = rat_mul_reduced(&no_edge, &parent_edge[u]);
        down_no_edge[u] = no_edge;
    }
    let mut up = vec![Rational::one(); n];
    for &u in order {
        let children: Vec<(usize, &Rational)> = adj[u]
            .iter()
            .filter(|(v, _)| *v != parent[u])
            .map(|(v, fe)| (*v, fe))
            .collect();
        let k = children.len();
        if k == 0 {
            continue;
        }
        let mut pref = Vec::with_capacity(k + 1);
        pref.push(if u == 0 || up[u].numerator >= up[u].denominator {
            Rational::one()
        } else {
            up[u].clone()
        });
        for &(c, _) in &children {
            let prev = pref.last().unwrap();
            let next = if down[c].numerator < down[c].denominator {
                rat_mul_reduced(prev, &down[c])
            } else {
                prev.clone()
            };
            pref.push(next);
        }
        let mut suff = Rational::one();
        for i in (0..k).rev() {
            let (c, fe) = children[i];
            let without_c = rat_mul_reduced(&pref[i], &suff);
            let q_u = rat_mul_reduced(&bases[u], fe);
            up[c] = rat_mul_reduced(&q_u, &without_c);
            if down[c].numerator < down[c].denominator {
                suff = rat_mul_reduced(&suff, &down[c]);
            }
        }
    }
    // Global edge lower bound lambda_V({parent[c], c}) = max(floor, up[c] * down_no_edge[c]).
    for c in 1..n {
        let p = parent[c];
        let raw = rat_mul_reduced(&up[c], &down_no_edge[c]);
        let lam = match floor {
            Some(fl) if !rat_ge(&raw, fl) => fl,
            _ => &raw,
        };
        let (scaled, rem) = (&lam.numerator * scale).div_rem(&lam.denominator);
        debug_assert!(rem.is_zero());
        adj_lam[p].push((c, scaled.clone()));
        adj_lam[c].push((p, scaled));
    }
    let floor_free_mask = match floor {
        None => full_mask(n),
        Some(fl) if fl.numerator.is_zero() => full_mask(n),
        Some(fl) => {
            let mut mask: Mask = 0;
            for u in 0..n {
                let mut pmin = bases[u].clone();
                if u != 0 && up[u].numerator < up[u].denominator {
                    pmin = rat_mul_reduced(&pmin, &up[u]);
                }
                for (v, _) in &adj[u] {
                    if *v == parent[u] {
                        continue;
                    }
                    if down[*v].numerator < down[*v].denominator {
                        pmin = rat_mul_reduced(&pmin, &down[*v]);
                    }
                }
                if rat_ge(&pmin, fl) {
                    mask |= 1 << u;
                }
            }
            mask
        }
    };
    (floor_free_mask, adj_lam)
}

fn detect_star_order(
    bases: &[Rational],
    adjacency: &[Vec<(usize, Rational)>],
) -> Option<(usize, Vec<usize>)> {
    let n = bases.len();
    if n < 3 {
        return None;
    }
    let center = adjacency
        .iter()
        .position(|neighbors| neighbors.len() + 1 == n)?;
    let mut leaves: Vec<(usize, BigUint, BigUint)> = adjacency[center]
        .iter()
        .map(|(leaf, edge)| {
            (
                *leaf,
                &bases[*leaf].numerator * &edge.numerator,
                &bases[*leaf].denominator * &edge.denominator,
            )
        })
        .collect();
    leaves.sort_unstable_by(|a, b| {
        let lhs = &a.1 * &b.2;
        let rhs = &b.1 * &a.2;
        match lhs.cmp(&rhs) {
            Ordering::Equal => a.0.cmp(&b.0),
            other => other,
        }
    });
    Some((
        center,
        leaves.into_iter().map(|(leaf, _, _)| leaf).collect(),
    ))
}

#[derive(Debug)]
struct BlockEntry {
    no_top: BigUint,
    top: Option<TopProduct>,
}

#[derive(Debug)]
struct TopProduct {
    rank: usize,
    scaled: BigUint,
}

struct VertexProduct {
    absent: BigUint,
    child: BigUint,
    top: BigUint,
    rank: usize,
}

impl VertexProduct {
    fn new(base: Rational, rooted: Option<(usize, Rational)>) -> Self {
        match rooted {
            None => Self {
                absent: base.denominator,
                child: base.numerator.clone(),
                top: base.numerator,
                rank: 0,
            },
            Some((rank, child)) => {
                let absent = base.denominator.lcm(&child.denominator);
                let top = base.numerator * (&absent / base.denominator);
                let child = child.numerator * (&absent / child.denominator);
                Self {
                    absent,
                    child,
                    top,
                    rank,
                }
            }
        }
    }

    fn lift(&mut self, lift: &BigUint) {
        self.absent *= lift;
        self.child *= lift;
        self.top *= lift;
    }
}

fn block_table(vertices: &[VertexProduct]) -> Box<[BlockEntry]> {
    (0..1usize << vertices.len())
        .map(|mask| {
            let mut selected = vertices
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0);
            let best = selected.by_ref().min_by_key(|(_, vertex)| vertex.rank);
            let factors = vertices.iter().enumerate().map(|(index, vertex)| {
                (
                    index,
                    if mask & (1 << index) != 0 {
                        &vertex.child
                    } else {
                        &vertex.absent
                    },
                )
            });
            let no_top = factors.clone().map(|(_, factor)| factor).product();
            let top = best.map(|(best_index, vertex)| TopProduct {
                rank: vertex.rank,
                scaled: factors
                    .map(|(index, factor)| {
                        if index == best_index {
                            &vertex.top
                        } else {
                            factor
                        }
                    })
                    .product(),
            });
            BlockEntry { no_top, top }
        })
        .collect()
}

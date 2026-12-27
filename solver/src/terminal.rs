//! Exclude nonlinear improvements on a single connected tree support.
//! Strip the terminal singleton suffix until the highest nonsingleton fork.
//! The peel order restricts *paths*, never the ordinary support memo.

use super::cardinality::CardinalityOracle;
use super::model::{Mask, PreparedCase, Rational, SearchDeadline};
use super::quotient_replay::{fits_factors, Down, Grid, FRACTION_BITS};
use super::startup_dual::Bounds;
use num_bigint::BigUint;

// Limit a failed certificate, including the cost of switching to exact LD
// pricing repeatedly. Yielding never certifies a support.
const MAX_VISITS: u64 = 22_500_000;
const MAX_CUTS: u64 = 700_000;
const MAX_CLOSURES: u64 = 256;

#[derive(Clone, Copy)]
struct Edge {
    vertex: usize,
    parent: usize,
    side: Mask,
    base: Down,
    q: Down,
    inverse: Down,
}

#[derive(Clone, Copy)]
struct Peel {
    neighbor: usize,
    rank: usize,
    inverse: Down,
}

#[derive(Clone, Copy)]
struct Residual {
    mask: Mask,
    leaves: Mask,
    top: usize,
    raw: Down,
}

#[derive(Default, serde::Serialize)]
pub(super) struct Stats {
    visits: u64,
    cuts: u64,
    closures: u64,
}

pub(super) struct Search<'a> {
    adj: &'a [Mask],
    grid: Grid<'a>,
    deadline: SearchDeadline,
    order: Vec<Edge>,
    // All leaves except possibly the top point toward the original root.
    toward_root: Vec<Option<Peel>>,
    toward_child: Vec<Vec<Peel>>,
    allowed: Vec<Mask>,
    proper: Vec<u128>,
    nonlinear: Vec<u128>,
    fork_floor: Vec<u128>,
    four_over_max_factor: Down,
    fuel: u64,
    pub(super) stats: Stats,
}

impl<'a> Search<'a> {
    pub(super) fn new<O: CardinalityOracle>(
        case: &'a PreparedCase<O>,
        startup: &Bounds,
        shape: Option<&[BigUint]>,
        deadline: &SearchDeadline,
    ) -> Option<Self> {
        let tree = case.factorized_tree()?;
        let full = case.graph.full;
        // A completed startup chart requires strictly positive, floor-free
        // factors. Keep the replay exponent guard for all directed products.
        if !fits_factors(tree, full) || tree.floor_free_mask != full {
            return None;
        }
        let grid = Grid { scale: &case.scale };
        let adj = &case.graph.adjacency;
        let mut directed = Vec::new();
        for (p, neighbors) in tree.adj_q.iter().enumerate() {
            for (v, q) in neighbors {
                directed.push((*v, p, q));
            }
        }
        // Compare exact rationals even when the lower grid ties.
        directed.sort_unstable_by(|(v, _, x), (u, _, y)| {
            (&x.numerator * &y.denominator)
                .cmp(&(&y.numerator * &x.denominator))
                .then(v.cmp(u))
        });
        let mut allowed = Vec::new();
        let mut ready: Mask = 0;
        let mut toward_root = vec![None; tree.n];
        let mut toward_child = vec![Vec::new(); tree.n];
        for (rank, (v, p, q)) in directed.into_iter().enumerate() {
            let peel = Peel {
                neighbor: p,
                rank,
                inverse: Down::from_rational(&Rational {
                    numerator: q.denominator.clone(),
                    denominator: q.numerator.clone(),
                }),
            };
            if tree.rooting.parent[v] == p {
                ready |= 1 << v;
                toward_root[v] = Some(peel);
            } else {
                toward_child[v].push(peel);
            }
            allowed.push(ready);
        }

        let mut order = Vec::with_capacity(tree.n - 1);
        for &v in &tree.rooting.order[1..] {
            let p = tree.rooting.parent[v];
            let q = &tree.adj_q[p].iter().find(|(u, _)| *u == v)?.1;
            order.push(Edge {
                vertex: v,
                parent: p,
                side: tree.rooting.side(full, v, p),
                base: Down::from_rational(&tree.raw_bases[v]),
                q: Down::from_rational(q),
                inverse: toward_root[v]?.inverse,
            });
        }
        // An original leaf can never lie on the joining edge of a fork.
        let f = order
            .iter()
            .filter(|e| !adj[e.vertex].is_power_of_two() && !adj[e.parent].is_power_of_two())
            .map(|e| &tree.rooting.parent_edge[e.vertex])
            .max_by(|x, y| (&x.numerator * &y.denominator).cmp(&(&y.numerator * &x.denominator)))?;
        let four_over_max_factor = Down::from_rational(&Rational {
            numerator: &f.denominator * 4u32,
            denominator: f.numerator.clone(),
        });

        let proper: Vec<_> = (0..=tree.n as u32)
            .map(|size| {
                if size <= 2 {
                    return 0;
                }
                startup
                    .proper(size)
                    .max(shape.map(|p| &p[size as usize]))
                    .map_or(0, |p| grid.down(p))
            })
            .collect();
        let nonlinear = (0..=tree.n as u32)
            .map(|size| {
                startup
                    .nonlinear_proper(size)
                    .map_or(0, |p| grid.down(p))
                    .max(proper[size as usize])
            })
            .collect();
        let fork_floor = (0..=tree.n)
            .map(|n| {
                (2..n.saturating_sub(1))
                    .map(|k| proper[k].saturating_add(proper[n - k]))
                    .min()
                    .unwrap_or(0)
            })
            .collect();
        Some(Self {
            adj,
            grid,
            deadline: deadline.slice(440),
            order,
            toward_root,
            toward_child,
            allowed,
            proper,
            nonlinear,
            fork_floor,
            four_over_max_factor,
            fuel: 0,
            stats: Stats::default(),
        })
    }

    pub(super) fn excludes(&mut self, mask: Mask, card: &BigUint, cap: &BigUint) -> bool {
        if self.stats.closures >= MAX_CLOSURES
            || self.stats.visits >= MAX_VISITS
            || self.stats.cuts >= MAX_CUTS
            || self.deadline.reached_now()
        {
            return false;
        }
        let upper = self.grid.up(cap);
        if upper == u128::MAX {
            return false;
        }
        let raw = Down::from_rational(&Rational {
            numerator: card.clone(),
            denominator: self.grid.scale.clone(),
        });
        let mut rem = mask;
        let mut leaves = 0;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if (self.adj[v] & mask).is_power_of_two() {
                leaves |= 1 << v;
            }
        }
        // Spend the long attempt on the first substantial suffix.
        self.fuel = if self.stats.visits < 100_000 {
            22_000_000
        } else {
            1024
        };
        let top = if mask & 1 != 0 {
            0
        } else {
            self.order
                .iter()
                .find(|e| mask & (1 << e.vertex) != 0)
                .unwrap()
                .vertex
        };
        let result = self.reject(
            Residual {
                mask,
                leaves,
                top,
                raw,
            },
            upper,
            None,
        );
        self.stats.closures += u64::from(result);
        result
    }

    // P(A)+P(B) >= 2 sqrt(P(S)/f). Round the available charge up before
    // squaring, and round 4 P(S)/max f down. Overflow falls back to cuts.
    fn no_fork(&self, raw: Down, size: usize, remaining: u128) -> bool {
        let room = remaining.saturating_sub(self.fork_floor[size]);
        let threshold = room.div_ceil(1u128 << (FRACTION_BITS / 2));
        threshold
            .checked_mul(threshold)
            .is_some_and(|x| raw.mul(self.four_over_max_factor).grid() >= x)
    }

    fn screen_forks(&mut self, mask: Mask, raw: Down, remaining: u128) -> bool {
        // The two products for a rooted side are formed independently. Never
        // divide by a downward-rounded factor to obtain a lower bound.
        let mut acc = [(Down::ONE, Down::ONE); Mask::BITS as usize];
        for &edge in self.order.iter().rev() {
            let Edge {
                vertex,
                parent,
                side,
                base,
                q,
                inverse,
            } = edge;
            if mask & (1 << vertex) == 0 || mask & (1 << parent) == 0 {
                continue;
            }
            self.stats.cuts += 1;
            let (prod, inv) = acc[vertex];
            let inv = inv.mul(inverse);
            let a = mask & side;
            let b = mask ^ a;
            if !a.is_power_of_two() && !b.is_power_of_two() {
                let x = prod
                    .mul(base)
                    .grid()
                    .saturating_add(self.proper[a.count_ones() as usize]);
                if x < remaining {
                    let y = raw
                        .mul(inv)
                        .grid()
                        .saturating_add(self.proper[b.count_ones() as usize]);
                    if y < remaining - x {
                        return false;
                    }
                }
            }
            let p = &mut acc[parent];
            p.0 = p.0.mul(prod.mul(q));
            p.1 = p.1.mul(inv);
        }
        true
    }

    // Choose a lexicographically largest optimal reverse suffix under
    // (multiplier, vertex). Two consecutive independent peels commute. A
    // larger second multiplier would strictly decrease the intermediate
    // charge after swapping; a tie would improve the lexicographic order.
    // Only the previous leaf’s neighbor may be newly available.
    fn candidates(&self, state: Residual, prev: Peel, size: usize, remaining: u128) -> Mask {
        let dependent = 1 << prev.neighbor;
        let child = state.raw.mul(prev.inverse);
        if child.grid().saturating_add(self.nonlinear[size - 1]) >= remaining {
            return state.leaves & dependent;
        }
        let mut leaves = state.leaves & (self.allowed[prev.rank] | dependent | (1 << state.top));
        // Two independent steps each divide by at most the previous q.
        // If neither a fork nor that second step fits, the first step must
        // expose a new leaf: its neighbor currently has degree two.
        let budget = remaining - child.grid();
        if child
            .mul(prev.inverse)
            .grid()
            .saturating_add(self.nonlinear[size - 2])
            >= budget
            && self.no_fork(child, size - 1, budget)
        {
            let mut independent = leaves & !dependent;
            while independent != 0 {
                let v = independent.trailing_zeros() as usize;
                independent &= independent - 1;
                let p = (self.adj[v] & state.mask).trailing_zeros() as usize;
                if !(self.adj[p] & state.mask & !(1 << v)).is_power_of_two() {
                    leaves &= !(1 << v);
                }
            }
        }
        leaves
    }

    fn reject(&mut self, state: Residual, cap: u128, prev: Option<Peel>) -> bool {
        let Residual {
            mask,
            leaves,
            top,
            raw,
        } = state;
        let size = mask.count_ones() as usize;
        let charge = raw.grid();
        if size < 4 || charge.saturating_add(self.nonlinear[size]) >= cap {
            return true;
        }
        self.stats.visits += 1;
        if self.fuel == 0 || self.stats.cuts >= MAX_CUTS || self.deadline.expired() {
            return false;
        }
        self.fuel -= 1;
        let remaining = cap - charge;
        if !self.no_fork(raw, size, remaining) && !self.screen_forks(mask, raw, remaining) {
            return false;
        }
        let mut options = prev.map_or(leaves, |p| self.candidates(state, p, size, remaining));
        while options != 0 {
            let v = options.trailing_zeros() as usize;
            options &= options - 1;
            let peel = if v == top {
                *self.toward_child[v]
                    .iter()
                    .find(|p| mask & (1 << p.neighbor) != 0)
                    .unwrap()
            } else {
                self.toward_root[v].unwrap()
            };
            if prev.is_some_and(|p| v != p.neighbor && peel.rank > p.rank) {
                continue;
            }
            let p = peel.neighbor;
            let child = mask ^ (1 << v);
            let mut active = leaves ^ (1 << v);
            if (self.adj[p] & child).is_power_of_two() {
                active |= 1 << p;
            }
            let next = Residual {
                mask: child,
                leaves: active,
                top: if v == top { p } else { top },
                raw: raw.mul(peel.inverse),
            };
            if !self.reject(next, remaining, Some(peel)) {
                return false;
            }
        }
        true
    }
}

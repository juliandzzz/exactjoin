//! Certified contractions for connected tied-EC incidence trees. Every emitted
//! cherry belongs to *some* optimum of the current problem. Its exact raw
//! product replaces the anchor (never its floored charge), so all enclosing
//! supports keep their price. The fixed internal charges add a constant.

use super::{full, index, parse_graph, Dyadic, Edge, Error, Mask, MAX_RELS};
use std::cmp::Ordering;

pub(crate) struct Forest {
    pub(crate) joins: Vec<(i32, i32)>,
    pub(crate) roots: Vec<i32>,
}

// A dimension of multiplier one, followed by a contracting subdimension.
struct Arm {
    dim: usize,
    sub: usize,
    ratio: Dyadic,
    pair: Dyadic,
}

// Vertex slots stay stable: replacing an anchor changes neither the ports nor
// the prices of surviving ECs. Only rank-two edges can disappear individually.
struct Tree {
    edges: Vec<Edge>,
    incident: Vec<Vec<usize>>,
    bases: Vec<Dyadic>,
    pinned: Mask,
    live: Mask,
    one: Dyadic,
    ids: Vec<i32>,
    joins: Vec<(i32, i32)>,
    limit: usize,
}

pub(crate) fn preprocess(
    offsets: &[u32],
    members: &[u32],
    bases: &[f64],
    factors: &[f64],
    pinned: Mask,
    target: usize,
) -> Result<Forest, Error> {
    let n = bases.len();
    if !(2..=MAX_RELS).contains(&n) || target == 0 || pinned & !full(n) != 0 {
        return Err(Error::Invalid);
    }
    let (edges, _) = parse_graph(n, offsets, members, factors, None)?;
    let bases = bases
        .iter()
        .copied()
        .map(Dyadic::new)
        .collect::<Result<_, _>>()?;
    if members.len() - factors.len() != n - 1 {
        return Err(Error::Uncertified);
    }
    let mut incident = vec![vec![]; n];
    for (j, e) in edges.iter().enumerate() {
        for v in vertices(e.ports) {
            incident[v].push(j);
        }
    }
    let mut tree = Tree {
        edges,
        incident,
        bases,
        pinned,
        live: full(n),
        one: Dyadic::new(1.)?,
        ids: (0..n as i32).collect(),
        joins: Vec::with_capacity(n - 1),
        limit: n.saturating_sub(target),
    };
    while tree.joins.len() < tree.limit {
        let first = index(tree.live);
        let edge = tree.incident[first][0];
        if tree.edges[edge].ports == tree.live {
            tree.single_ec(edge);
            break;
        }
        if let Some(hub) = vertices(tree.live)
            .find(|&v| tree.incident[v].len() + 1 == tree.live.count_ones() as usize)
        {
            tree.star(hub);
            break;
        }
        // A two-hop hub has maximum degree except on a five-vertex path,
        // where checking each tied candidate also finds its middle vertex.
        let degree = vertices(tree.live)
            .map(|v| tree.incident[v].len())
            .max()
            .unwrap();
        if degree >= 2
            && vertices(tree.live)
                .any(|v| tree.incident[v].len() == degree && tree.snowflake(v).is_some())
        {
            break;
        }
        let Some((leaf, anchor, edge)) = tree.cherry() else {
            break;
        };
        tree.merge(anchor, leaf);
        let q = tree.multiplier(leaf, edge);
        tree.bases[anchor].multiply(&q);
        tree.incident[anchor].retain(|&e| e != edge);
    }
    Ok(Forest {
        joins: tree.joins,
        roots: vertices(tree.live).map(|v| tree.ids[v]).collect(),
    })
}

fn vertices(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let v = index(mask);
        mask &= mask - 1;
        Some(v)
    })
}

// Equal values can have different shifts after multiplication, including zero.
fn compare(a: &Dyadic, b: &Dyadic) -> Ordering {
    match a.shift.cmp(&b.shift) {
        Ordering::Equal => a.num.cmp(&b.num),
        Ordering::Less => a.scaled(b.shift).cmp(&b.num),
        Ordering::Greater => a.num.cmp(&b.scaled(a.shift)),
    }
}

impl Tree {
    fn merge(&mut self, a: usize, b: usize) {
        self.joins.push((self.ids[a], self.ids[b]));
        self.ids[a] = (self.ids.len() + self.joins.len() - 1) as i32;
        self.live ^= 1 << b;
    }

    fn multiplier(&self, v: usize, e: usize) -> Dyadic {
        let mut q = self.bases[v].clone();
        q.multiply(&self.edges[e].factor);
        q
    }

    // Every star plan is a hub spine. Adjacent exchange sorts by exact q,
    // including expanding leaves. Never skip a strictly cheaper pinned leaf.
    fn star(&mut self, hub: usize) {
        if self.pinned & (1 << hub) != 0 {
            return;
        }
        let mut leaves: Vec<_> = vertices(self.live ^ (1 << hub))
            .map(|x| {
                (
                    self.multiplier(x, self.incident[x][0]),
                    self.pinned & (1 << x) != 0,
                    x,
                )
            })
            .collect();
        leaves.sort_by(|a, b| compare(&a.0, &b.0).then(a.1.cmp(&b.1)));
        for (_, pinned, x) in leaves {
            if pinned || self.joins.len() == self.limit {
                break;
            }
            self.merge(hub, x);
        }
    }

    fn other(&self, v: usize, edge: usize) -> Option<usize> {
        let rest = self.edges[edge].ports ^ (1 << v);
        rest.is_power_of_two().then(|| index(rest))
    }

    // A neutral dimension can be deferred to just before its filter: every
    // intervening hub multiplier is <= 1. At hub cardinality H, completing an
    // arm then costs F(H*r) + min(F(H), F(pair)), F(x)=max(x,floor). The
    // alternatives are joining the dimension first or preassembling the pair.
    // For r_i <= r_j and pair_i <= pair_j, i first saves on both terms:
    // the reduction min(F(H),cap)-min(F(H*r),cap) from deferring the other
    // arm increases with cap and decreases with r. Reject conflicting orders.
    fn snowflake(&mut self, hub: usize) -> Option<()> {
        let mut arms = Vec::new();
        let mut singles = Vec::new();
        for &e in &self.incident[hub] {
            let dim = self.other(hub, e)?;
            if !compare(&self.multiplier(dim, e), &self.one).is_eq() {
                return None;
            }
            let next = match self.incident[dim].as_slice() {
                [_] => {
                    singles.push(dim);
                    continue;
                }
                &[a, b] => {
                    if a == e {
                        b
                    } else {
                        a
                    }
                }
                _ => return None,
            };
            let sub = self.other(dim, next)?;
            let ratio = self.multiplier(sub, next);
            if self.incident[sub].len() != 1 || compare(&ratio, &self.one).is_gt() {
                return None;
            }
            let mut pair = self.bases[dim].clone();
            pair.multiply(&ratio);
            arms.push(Arm {
                dim,
                sub,
                ratio,
                pair,
            });
        }
        arms.sort_by(|a, b| compare(&a.ratio, &b.ratio).then_with(|| compare(&a.pair, &b.pair)));
        if arms
            .windows(2)
            .any(|w| compare(&w[0].pair, &w[1].pair).is_gt())
        {
            return None;
        }

        // Emit all available independent cherries before touching the hub.
        // A pinned boundary blocks the hub prefix, not later preassemblies.
        let mut hub_rows = self.bases[hub].clone();
        let mut prefix = Vec::new();
        for arm in arms {
            if compare(&arm.pair, &hub_rows).is_le() {
                if self.pinned & ((1 << arm.dim) | (1 << arm.sub)) != 0 {
                    // Keep the entire unavailable pair out of the hub prefix.
                    prefix.push(index(self.pinned & ((1 << arm.dim) | (1 << arm.sub))));
                } else {
                    self.merge(arm.dim, arm.sub);
                    if self.joins.len() == self.limit {
                        return Some(());
                    }
                    prefix.push(arm.dim);
                }
            } else {
                prefix.extend([arm.dim, arm.sub]);
            }
            hub_rows.multiply(&arm.ratio);
        }
        for port in prefix.into_iter().chain(singles) {
            if self.pinned & ((1 << hub) | (1 << port)) != 0 || self.joins.len() == self.limit {
                break;
            }
            self.merge(hub, port);
        }
        Some(())
    }

    // Moving a pendant x (multiplier q) to the bottom of its anchor spine
    // replaces the intervening raw charges B1,...,Bt by q*B0,...,q*B(t-1).
    // A lower bound q on each attachment ratio gives q*Bi <= B(i+1).
    // For q <= 1 an alternative is just q*B0 <= Bt: pair q*Bi with Bi
    // for 1 <= i < t. Both comparisons survive any monotone floor.
    fn cherry(&self) -> Option<(usize, usize, usize)> {
        for x in vertices(self.live & !self.pinned) {
            if self.incident[x].len() != 1 {
                continue;
            }
            let e = self.incident[x][0];
            let ports = self.edges[e].ports;
            if ports.count_ones() != 2 || ports & self.pinned != 0 {
                continue;
            }
            let a = index(ports ^ (1 << x));
            let q = self.multiplier(x, e);
            let safe = if compare(&q, &self.one).is_gt() {
                self.grows(a, e, &q)
            } else {
                let (min, swaps) = self.extension(a, e, &q);
                swaps || compare(&q, &min).is_le()
            };
            if safe {
                return Some((x, a, e));
            }
        }
        None
    }

    // In a rooted incidence tree, a connected extension selects independent
    // child ports, paying the parent EC once per selected port. Each selected
    // port recursively admits the same choice. The empty extension costs 1.
    // Each individual attachment anywhere on the spine is a nonempty
    // subset of sibling ports of one EC, with arbitrary extensions below.
    // Its multiplier is at least that EC's product of sub-unit minima.
    fn extension(&self, v: usize, parent: usize, threshold: &Dyadic) -> (Dyadic, bool) {
        let mut product = self.one.clone();
        let mut swaps = true;
        for &e in &self.incident[v] {
            if e == parent {
                continue;
            }
            let mut block = self.one.clone();
            for w in vertices(self.edges[e].ports ^ (1 << v)) {
                let mut q = self.multiplier(w, e);
                if self.incident[w].len() > 1 {
                    let (descendants, valid) = self.extension(w, e, threshold);
                    q.multiply(&descendants);
                    swaps &= valid;
                }
                if compare(&q, &self.one).is_lt() {
                    block.multiply(&q);
                }
            }
            swaps &= compare(&block, threshold).is_ge();
            product.multiply(&block);
        }
        (product, swaps)
    }

    fn grows(&self, v: usize, parent: usize, q: &Dyadic) -> bool {
        self.incident[v].iter().all(|&e| {
            e == parent
                || vertices(self.edges[e].ports ^ (1 << v))
                    .all(|w| compare(&self.multiplier(w, e), q).is_ge() && self.grows(w, e, q))
        })
    }

    // With a single EC and all b*f <= 1, the kth postorder join contains
    // at most k+1 ports, hence costs at least the product of the k+1 smallest
    // bases times f^k. A sorted chain realizes all these bounds simultaneously.
    fn single_ec(&mut self, e: usize) {
        let mut ports: Vec<_> = vertices(self.live).collect();
        let pinned = |v: usize| self.pinned & (1 << v) != 0;
        ports.sort_by(|&a, &b| {
            compare(&self.bases[a], &self.bases[b]).then_with(|| pinned(a).cmp(&pinned(b)))
        });
        let first = ports[0];
        let last = ports[ports.len() - 1];
        // With only two ports the split is forced, regardless of the multipliers.
        if ports.len() == 2 || compare(&self.multiplier(last, e), &self.one).is_le() {
            if pinned(first) {
                return;
            }
            for &v in &ports[1..] {
                if self.joins.len() == self.limit || self.pinned & (1 << v) != 0 {
                    break;
                }
                self.merge(first, v);
            }
        } else if compare(&self.bases[first], &self.bases[last]).is_eq() {
            self.balanced(&ports);
        }
    }

    // Expanding weighted twins: F(k)=max(floor,b*(b*f)^(k-1)) is convex.
    // The balanced cost D(1)=0, D(k)=F(k)+D(k/2 down)+D(k/2 up) is convex
    // by induction (differences of the child sum repeat each delta twice;
    // D(3)-2D(2)=F(3)-F(2)>=0). Thus balancing minimizes every split.
    fn balanced(&mut self, ports: &[usize]) -> Option<usize> {
        if self.joins.len() == self.limit {
            return None;
        }
        if ports.len() == 1 {
            return (self.pinned & (1 << ports[0]) == 0).then_some(ports[0]);
        }
        let (left, right) = ports.split_at(ports.len() / 2);
        let a = self.balanced(left);
        let b = self.balanced(right);
        let (a, b) = (a?, b?);
        if self.joins.len() == self.limit {
            return None;
        }
        self.merge(a, b);
        Some(a)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent subset DP. Bases are integers and factors multiples of 1/4;
    // 2*(n-1) fractional bits suffice for every connected or disconnected set.
    struct Oracle {
        edges: Vec<(usize, u64)>,
        bases: Vec<u64>,
        floor: u64,
        scale: u64,
    }

    impl Oracle {
        fn crosses(&self, a: usize, b: usize) -> bool {
            self.edges.iter().any(|&(e, _)| a & e != 0 && b & e != 0)
        }

        fn charge(&self, s: usize) -> u64 {
            let mut raw = self.scale;
            for (v, &base) in self.bases.iter().enumerate() {
                if s & (1 << v) != 0 {
                    raw *= base;
                }
            }
            for &(edge, factor) in &self.edges {
                for _ in 1..(s & edge).count_ones() {
                    raw = raw * factor / 4;
                }
            }
            raw.max(self.scale * self.floor)
        }

        fn optimum(&self, leaves: &[usize]) -> u64 {
            let mut cost = vec![u64::MAX; 1 << leaves.len()];
            let mut mask = vec![0; cost.len()];
            for s in 1..cost.len() {
                mask[s] = mask[s & (s - 1)] | leaves[s.trailing_zeros() as usize];
                if s.is_power_of_two() {
                    cost[s] = 0;
                    continue;
                }
                let mut a = (s - 1) & s;
                while a != 0 {
                    let b = s ^ a;
                    if a < b
                        && cost[a] != u64::MAX
                        && cost[b] != u64::MAX
                        && self.crosses(mask[a], mask[b])
                    {
                        cost[s] = cost[s].min(cost[a] + cost[b] + self.charge(mask[s]));
                    }
                    a = (a - 1) & s;
                }
            }
            *cost.last().unwrap()
        }

        fn verify(&self, pinned: usize, target: usize) -> usize {
            let n = self.bases.len();
            let mut offsets = vec![0];
            let mut members = vec![];
            let mut factors = vec![];
            for &(edge, f) in &self.edges {
                members.extend(vertices(edge as u128).map(|v| v as u32));
                offsets.push(members.len() as u32);
                factors.push(f as f64 / 4.);
            }
            let bases: Vec<_> = self.bases.iter().map(|&v| v as f64).collect();
            let forest =
                preprocess(&offsets, &members, &bases, &factors, pinned as u128, target).unwrap();
            let mut nodes: Vec<usize> = (0..n).map(|v| 1 << v).collect();
            let best = self.optimum(&nodes);
            let mut fixed = 0;
            for (l, r) in forest.joins {
                let a = std::mem::take(&mut nodes[l as usize]);
                let b = std::mem::take(&mut nodes[r as usize]);
                assert!(self.crosses(a, b));
                assert_eq!(a & b | (a | b) & pinned, 0);
                fixed += self.charge(a | b);
                nodes.push(a | b);
            }
            let mut union = 0;
            let mut roots = vec![];
            for i in forest.roots {
                let support = std::mem::take(&mut nodes[i as usize]);
                assert_ne!(support, 0);
                assert_eq!(support & union, 0);
                union |= support;
                roots.push(support);
            }
            assert_eq!(union, (1 << n) - 1);
            assert!(nodes.iter().all(|&x| x == 0));
            assert!(roots.len() >= target.min(n));
            let remaining = self.optimum(&roots);
            assert_ne!(remaining, u64::MAX);
            assert_eq!(
                best,
                fixed + remaining,
                "edges={:?} bases={:?} roots={roots:?}",
                self.edges,
                self.bases
            );
            roots.len()
        }
    }

    #[test]
    fn random_forests_preserve_the_labeled_optimum() {
        let mut seed = 0x5eeda123u64;
        let mut draw = |m: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % m
        };
        for shape in 0..5 {
            let mut reduced = 0;
            for _ in 0..160 {
                let n = 3 + draw(6);
                let mut next = 1;
                let mut edges = vec![];
                while next < n {
                    let parent = match shape {
                        0 => 0,              // star
                        1 => next - 1,       // chain
                        2 => (next - 1) / 2, // snowflake
                        _ => draw(next),
                    };
                    let count = if shape == 4 {
                        1 + draw((n - next).min(3))
                    } else {
                        1
                    };
                    let ports = (1 << parent) | (((1 << count) - 1) << next);
                    edges.push((ports, [0, 1, 2, 3, 4, 8][draw(6)]));
                    next += count;
                }
                let model = Oracle {
                    edges,
                    bases: (0..n).map(|_| draw(9) as u64).collect(),
                    floor: [0, 1, 8][draw(3)],
                    scale: 1 << (2 * (n - 1)),
                };
                let pins = draw(1 << n) & draw(1 << n);
                if model.verify(pins, 1 + draw(n - 1)) < n {
                    reduced += 1;
                }
            }
            assert!(reduced > 10, "vacuous shape {shape}: {reduced}");
        }
    }

    #[test]
    fn two_port_wing_has_only_one_split_even_when_expanding() {
        let wing = Oracle {
            edges: vec![(3, 1)],
            bases: vec![16, 3],
            floor: 1,
            scale: 4,
        };
        assert_eq!(wing.verify(0, 1), 1);
        assert_eq!(wing.verify(0, 2), 2);
        assert_eq!(wing.verify(1, 1), 2);
        assert_eq!(wing.verify(2, 1), 2);
    }

    #[test]
    fn weighted_twins_and_pinned_star_boundaries() {
        for n in 3..=8 {
            for b in [1, 2, 5] {
                let oracle = Oracle {
                    edges: vec![((1 << n) - 1, 2)],
                    bases: vec![b; n],
                    floor: 3,
                    scale: 1 << (2 * (n - 1)),
                };
                assert_eq!(oracle.verify(0, 1), 1);
                oracle.verify(1 << (n - 1), 1);
            }
        }
        let star = Oracle {
            edges: vec![(3, 1), (5, 2), (9, 4), (17, 8)],
            bases: vec![4; 5],
            floor: 1,
            scale: 256,
        };
        assert_eq!(star.verify(1, 2), 5);
        assert_eq!(star.verify(4, 2), 4);
        assert_eq!(star.verify(16, 2), 2);
    }

    #[test]
    fn neutral_snowflake_switches_from_preassembly_to_deferral() {
        for hub in [1, 3, 8, 64] {
            for floor in [0, 1, 5] {
                for r in 0..=4 {
                    let model = Oracle {
                        bases: vec![hub, 4, 1, 4, 2, 4, 3, 4],
                        edges: vec![(3, 1), (6, r), (9, 1), (24, 1), (33, 1), (96, 1), (129, 1)],
                        floor,
                        scale: 1 << 14,
                    };
                    assert_eq!(model.verify(0, 1), 1);
                    model.verify(1, 2);
                    model.verify(2, 2);
                    model.verify(4, 2);
                    model.verify(128, 3);
                }
            }
        }
    }

    #[test]
    fn high_pin_and_expanding_odd_chain() {
        let ports: Vec<_> = (0..128).collect();
        let tree = preprocess(&[0, 128], &ports, &[2.; 128], &[1.], 1 << 127, 2).unwrap();
        assert!(tree.roots.contains(&127));
        assert!(tree.roots.len() < 12);
        let path = Oracle {
            edges: vec![(3, 4), (6, 4), (12, 4), (24, 4)],
            bases: vec![2; 5],
            floor: 0,
            scale: 256,
        };
        assert!(path.verify(0, 1) < 5);
    }
}

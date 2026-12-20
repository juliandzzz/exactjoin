//! Positive dyadic, floor-free research prototype. Bits 0..k are the unrestricted cyclic
//! core; each remaining tree has exactly one attachment edge to a core anchor.
use std::cmp::Ordering;
use std::collections::HashMap;

const UNIT: i128 = 1 << 24;
type Edge = (usize, usize, i32); // factor is 2^exponent

struct Case {
    k: usize,
    base: Vec<i32>,
    edges: Vec<Edge>,
    // One entry per wing vertex (in parent-before-child order): parent and log2(q).
    wing: Vec<(usize, i32)>,
}

impl Case {
    fn core(base: &[i32], edges: &[Edge]) -> Self {
        Self {
            k: base.len(),
            base: base.to_vec(),
            edges: edges.to_vec(),
            wing: vec![],
        }
    }

    fn attach(&mut self, parent: usize, base: i32, q: i32) {
        let v = self.base.len();
        assert!(parent < v);
        self.edges.push((parent, v, q - base));
        self.wing.push((parent, q));
        self.base.push(base);
    }

    fn full(&self) -> u64 {
        (1 << self.base.len()) - 1
    }

    fn card(&self, s: u64) -> i128 {
        let has = |v: usize| (s >> v) & 1 != 0;
        let bases: i32 = (0..self.base.len())
            .filter(|&v| has(v))
            .map(|v| self.base[v])
            .sum();
        let edges: i32 = self
            .edges
            .iter()
            .filter(|&&(u, v, _)| has(u) && has(v))
            .map(|e| e.2)
            .sum();
        pow2(bases + edges)
    }

    fn crossing(&self, l: u64, r: u64) -> bool {
        self.edges
            .iter()
            .any(|&(u, v, _)| (l >> u) & (r >> v) & 1 != 0 || (l >> v) & (r >> u) & 1 != 0)
    }

    // A non-singleton wing-only operand has a proper cherry wholly outside the core.
    // Attachment pairs are not obstructions, however cheap they may be.
    fn wing_cherry_threshold(&self) -> Option<i128> {
        self.edges
            .iter()
            .filter(|&&(u, v, _)| u >= self.k && v >= self.k)
            .map(|&(u, v, _)| self.card((1 << u) | (1 << v)))
            .min()
            .map(|c| c + self.card(self.full()))
    }
}

fn pow2(e: i32) -> i128 {
    assert!((-24..=100).contains(&e), "dyadic fixture exponent {e}");
    1 << (24 + e)
}

struct Block {
    vertices: Vec<usize>,
    end: i32,
    sum: i128,
}

impl Block {
    fn rank(&self, other: &Self) -> Ordering {
        ((pow2(self.end) - UNIT) * other.sum).cmp(&((pow2(other.end) - UNIT) * self.sum))
    }
}

// Child chains have nondecreasing rank. Stable merge, then pool precisely the
// descending prefix with its parent; compound costs are sums of exact prefix products.
fn anchor_chain(g: &Case, anchor: usize) -> Vec<Block> {
    fn children(g: &Case, u: usize) -> Vec<Block> {
        let mut blocks = Vec::new();
        for (i, &(parent, q)) in g.wing.iter().enumerate() {
            if parent != u {
                continue;
            }
            let v = g.k + i;
            let below = children(g, v);
            let mut first = Block {
                vertices: vec![v],
                end: q,
                sum: pow2(q),
            };
            let mut iter = below.into_iter().peekable();
            while iter
                .peek()
                .is_some_and(|b| b.rank(&first) != Ordering::Greater)
            {
                let child = iter.next().unwrap();
                for w in child.vertices {
                    first.end += g.wing[w - g.k].1;
                    first.sum += pow2(first.end);
                    first.vertices.push(w);
                }
            }
            blocks.push(first);
            blocks.extend(iter);
        }
        blocks.sort_by(Block::rank);
        blocks
    }
    children(g, anchor)
}

struct Canonical {
    cost: i128,
    states: usize,
    blocks: usize,
}

// Project every canonical state onto a core mask and one complete block prefix per
// present anchor. Each core cut (including singleton sides) routes wings with their
// own anchor. Each other terminal choice peels one complete block at one anchor.
fn canonical(g: &Case) -> Canonical {
    let chains: Vec<_> = (0..g.k).map(|a| anchor_chain(g, a)).collect();
    let prefixes: Vec<Vec<u64>> = chains
        .iter()
        .map(|chain| {
            let mut p = vec![0];
            for b in chain {
                p.push(
                    b.vertices
                        .iter()
                        .fold(*p.last().unwrap(), |s, &v| s | (1 << v)),
                );
            }
            p
        })
        .collect();
    let m = 1usize << g.k;
    let mut lifted = vec![0u64; m];
    let mut dp = HashMap::new();
    for core in 1..m {
        let a = core.trailing_zeros() as usize;
        lifted[core] = lifted[core & (core - 1)] | (1 << a) | prefixes[a].last().unwrap();
        let mut supports = vec![core as u64];
        for (u, prefix) in prefixes.iter().enumerate() {
            if core & (1 << u) != 0 && prefix.len() > 1 {
                supports = supports
                    .into_iter()
                    .flat_map(|s| prefix.iter().map(move |p| s | p))
                    .collect();
            }
        }
        supports.sort_unstable();
        for s in supports {
            let mut best = s.is_power_of_two().then_some(0i128);
            for chain in &chains {
                if let Some(b) = chain.iter().rev().find(|b| s & (1 << b.vertices[0]) != 0) {
                    let mut rest = s;
                    let mut pay = 0;
                    for &v in b.vertices.iter().rev() {
                        pay += g.card(rest);
                        rest ^= 1 << v;
                    }
                    if let Some(&prior) = dp.get(&rest) {
                        let z = prior + pay;
                        best = Some(best.map_or(z, |x| x.min(z)));
                    }
                }
            }
            let mut left = (core - 1) & core;
            while left != 0 {
                let right = core ^ left;
                if left < right && g.crossing(left as u64, right as u64) {
                    if let (Some(&x), Some(&y)) =
                        (dp.get(&(s & lifted[left])), dp.get(&(s & lifted[right])))
                    {
                        let z = x + y + g.card(s);
                        best = Some(best.map_or(z, |x| x.min(z)));
                    }
                }
                left = (left - 1) & core;
            }
            if let Some(z) = best {
                dp.insert(s, z);
            }
        }
    }
    Canonical {
        cost: dp[&g.full()],
        states: dp.len(),
        blocks: chains.iter().map(Vec::len).sum(),
    }
}

// Independent unrestricted bushy DP: no core, parent, budget or order information.
fn oracle(g: &Case) -> i128 {
    oracle_avoiding(g, None)
}

fn oracle_avoiding(g: &Case, banned: Option<(usize, usize)>) -> i128 {
    let full = g.full() as usize;
    assert!(full < (1 << 12));
    let mut dp = vec![None; full + 1];
    for s in 1..=full {
        if s.is_power_of_two() {
            dp[s] = Some(0);
            continue;
        }
        let mut l = (s - 1) & s;
        while l != 0 {
            let r = s ^ l;
            if l < r && Some((l, r)) != banned && g.crossing(l as u64, r as u64) {
                if let (Some(a), Some(b)) = (dp[l], dp[r]) {
                    let z = a + b + g.card(s as u64);
                    dp[s] = Some(dp[s].map_or(z, |old: i128| old.min(z)));
                }
            }
            l = (l - 1) & s;
        }
    }
    dp[full].unwrap()
}

fn diamond() -> Case {
    Case::core(
        &[0, 5, 4, 5],
        &[(0, 1, -5), (1, 2, -4), (2, 0, -1), (1, 3, -4), (2, 3, -2)],
    )
}

#[test]
fn certified_small_forests_match_unrestricted_bushy_dp() {
    // All four-vertex increasing wing forests over two anchors, all q in {1/2,2}.
    for p1 in [0, 3] {
        for p2 in [0, 3, 4] {
            for p3 in [0, 3, 4, 5] {
                for p4 in [0, 3, 4, 5, 6] {
                    for bits in 0u32..16 {
                        let mut g = diamond();
                        for (i, p) in [p1, p2, p3, p4].into_iter().enumerate() {
                            g.attach(p, 16, if (bits >> i) & 1 != 0 { 1 } else { -1 });
                        }
                        let z = canonical(&g).cost;
                        assert!(g.wing_cherry_threshold().is_none_or(|t| z <= t));
                        assert_eq!(z, oracle(&g));
                    }
                }
            }
        }
    }
}

#[test]
fn distinct_anchors_straddle_a_bushy_core_cut() {
    let mut g = Case::core(
        &[1, 2, 4, 0],
        &[(0, 1, 1), (1, 2, 0), (2, 0, -3), (1, 3, 0), (2, 3, 1)],
    );
    g.attach(0, 8, -1);
    g.attach(0, 8, 1);
    g.attach(3, 8, -2);
    assert_eq!(g.wing_cherry_threshold(), None);
    let z = canonical(&g).cost;
    assert_eq!(z, 89 * UNIT / 4);
    assert_eq!(z, oracle(&g));
    // Each unordered split is mandatory: the optimum interleaves a core-core bushy
    // join (21|72), an anchor-0 append (32|93), and a singleton CORE peel (2|125).
    for split in [(1, 16), (4, 17), (8, 64), (21, 72), (32, 93), (2, 125)] {
        assert!(oracle_avoiding(&g, Some(split)) > z);
    }
}

#[test]
fn two_vertex_wing_can_require_preassembly() {
    let mut g = Case::core(&[1, 1, 1], &[(0, 1, 0), (1, 2, 0), (2, 0, 0)]);
    g.attach(0, 0, 0);
    g.attach(3, 0, 0);
    assert_eq!(canonical(&g).cost, 16 * UNIT);
    assert_eq!(oracle(&g), 15 * UNIT);
    assert_eq!(g.wing_cherry_threshold(), Some(9 * UNIT));
}

#[test]
fn second_crossing_edge_invalidates_single_edge_rank() {
    let g = Case::core(
        &[4, 4, 4, 1],
        &[(0, 1, -8), (0, 2, -2), (1, 2, -2), (0, 3, 0)],
    );
    // From 01, using either one of the two edges to 2 predicts q2=4 > q3=2.
    // Paying both predicates gives q2=1; the true optimum must append 2 first.
    let seed = 0b0011;
    let wrong = g.card(seed) + g.card(seed | 0b1000) + g.card(g.full());
    assert_eq!((wrong, oracle(&g)), (5 * UNIT, 4 * UNIT));
}

#[test]
fn heavy_bridge_lobe_still_cannot_drop_its_chord() {
    // A=0 is the core. Triangle rxy=123 is attached only at Ar; z=4 is a second
    // wing. All wing-internal cherries cost at least 64. Dropping xy leaves two
    // q=4 siblings below r, falsely ranking independent q_z=2 ahead of both.
    let g = Case::core(
        &[0, 6, 6, 6, 6],
        &[(0, 1, -6), (1, 2, -4), (1, 3, -4), (2, 3, -6), (0, 4, -5)],
    );
    let path_cost = |steps: [u64; 4]| steps.iter().map(|&s| g.card(s)).sum::<i128>();
    assert_eq!(path_cost([3, 19, 23, 31]), 23 * UNIT / 2); // rzxy
    assert_eq!(path_cost([3, 7, 15, 31]), 23 * UNIT / 4); // rxyz
    assert_eq!(oracle(&g), 23 * UNIT / 4);
}

#[test]
fn floor_reverses_normalized_chain_order() {
    // Parent x -> y, independent z; start P=1, q=(2,1/8,7/8). All prefix
    // products in units of 1/32; raw products, not clipped outputs, propagate.
    let costs = |floor| {
        [[64i32, 8, 7], [64, 56, 7], [28, 56, 7]]
            .map(|path| path.map(|p| p.max(floor)).iter().sum::<i32>())
    };
    assert_eq!(costs(0), [79, 127, 91]); // xyz, xzy, zxy
    assert_eq!(costs(32), [128, 152, 120]);
}

#[test]
fn diamond_with_certified_wings_scales_to_fifty() {
    for n in 20..=50 {
        let mut g = diamond();
        while g.base.len() < n {
            let parent = g.base.len();
            let q = if parent % 4 == 0 { 1 } else { 2 };
            g.attach(0, 16, q);
            if g.base.len() < n {
                g.attach(parent, 16, -q);
            }
        }
        let z = canonical(&g);
        let threshold = g.wing_cherry_threshold().unwrap();
        assert!(z.cost <= threshold);
        assert_eq!(z.blocks, (n - 4).div_ceil(2));
        assert_eq!(z.states, 14 + 7 * z.blocks);
        if n % 2 == 0 {
            // One legal witness: solve the diamond (7/4), append every two-vertex
            // twig at P(K)=1/4. The recurrence independently considers all core cuts.
            let pair_cost = 3 * z.blocks.div_ceil(2) + 5 * (z.blocks / 2);
            assert_eq!(z.cost, (7 + pair_cost as i128) * UNIT / 4);
        }
        if [20, 30, 40, 50].contains(&n) {
            eprintln!(
                "n={n} blocks={} canonical_states={} optimum/UNIT={}/{} threshold/UNIT={}/{}",
                z.blocks, z.states, z.cost, UNIT, threshold, UNIT
            );
        }
    }
}

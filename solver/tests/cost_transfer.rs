//! Exact bounded fixtures; integer cardinality ticks share one denominator per graph.
//! This reference probe tests the cost recurrence, not the production C_out-only solver.

#[derive(Clone, Copy, Debug)]
enum Model {
    Output,
    Smaller(u64),
    Oriented { build: u64, probe: u64 },
}

impl Model {
    fn toll(self, out: u64, left: u64, right: u64) -> u64 {
        out + match self {
            Self::Output => 0,
            Self::Smaller(alpha) => alpha * left.min(right),
            Self::Oriented { build, probe } => build * left + probe * right,
        }
    }

    fn free(self, out: u64, x: u64, y: u64) -> u64 {
        self.toll(out, x, y).min(self.toll(out, y, x))
    }
}

const MODELS: [Model; 5] = [
    Model::Output,
    Model::Smaller(1),
    Model::Oriented { build: 2, probe: 1 },
    Model::Oriented { build: 1, probe: 2 },
    Model::Oriented { build: 2, probe: 2 },
];

struct Graph {
    adj: Vec<usize>,
    card: Vec<u64>,
    connected: Vec<bool>,
}

impl Graph {
    fn table(n: usize, edges: &[(usize, usize)], card: Vec<u64>) -> Self {
        assert_eq!(card.len(), 1 << n);
        let mut adj = vec![0; n];
        for &(u, v) in edges {
            adj[u] |= 1 << v;
            adj[v] |= 1 << u;
        }
        let connected = (0..card.len())
            .map(|s| {
                let mut seen = s.isolate_lowest_one();
                loop {
                    let next = adj
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| seen & (1 << i) != 0)
                        .fold(seen, |acc, (_, nbr)| acc | (nbr & s));
                    if next == seen {
                        return s != 0 && next == s;
                    }
                    seen = next;
                }
            })
            .collect();
        Self {
            adj,
            card,
            connected,
        }
    }

    fn crosses(&self, x: usize, y: usize) -> bool {
        self.adj
            .iter()
            .enumerate()
            .any(|(i, nbr)| x & (1 << i) != 0 && nbr & y != 0)
    }

    fn cuts(&self, s: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        std::iter::successors(Some((s - 1) & s), move |&x| (x != 0).then(|| (x - 1) & s))
            .map(move |x| (x, s ^ x))
            .filter(|&(x, y)| x < y && self.connected[x] && self.connected[y])
    }

    fn cherry_bound(&self, s: usize, model: Model) -> u64 {
        if s.is_power_of_two() {
            return 0;
        }
        let root = self
            .cuts(s)
            .map(|(x, y)| model.free(self.card[s], self.card[x], self.card[y]))
            .min()
            .unwrap();
        if s.count_ones() == 2 {
            return root;
        }
        let cherry = (1..=s)
            .filter(|&e| e & s == e && e.count_ones() == 2 && self.connected[e])
            .map(|e| {
                let u = e.isolate_lowest_one();
                model.free(self.card[e], self.card[u], self.card[e ^ u])
            })
            .min()
            .unwrap();
        root + cherry
    }
}

// One memo entry per connected support; no orientation state survives above a join.
struct Probe<'a> {
    g: &'a Graph,
    model: Model,
    lower: Vec<u64>,
    exact: Vec<Option<u64>>,
}

impl<'a> Probe<'a> {
    fn new(g: &'a Graph, model: Model) -> Self {
        let lower = (0..g.card.len())
            .map(|s| {
                if g.connected[s] {
                    g.cherry_bound(s, model)
                } else {
                    0
                }
            })
            .collect();
        let exact = (0..g.card.len())
            .map(|s| s.is_power_of_two().then_some(0))
            .collect();
        Self {
            g,
            model,
            lower,
            exact,
        }
    }

    fn below(&mut self, s: usize, cap: u64) -> Option<u64> {
        if self.lower[s] >= cap {
            return None;
        }
        if let Some(z) = self.exact[s] {
            return (z < cap).then_some(z);
        }
        let g = self.g;
        let mut best = cap;
        for (x, y) in g.cuts(s) {
            let toll = self.model.free(g.card[s], g.card[x], g.card[y]);
            if toll + self.lower[x] + self.lower[y] >= best {
                continue;
            }
            if let Some(a) = self.below(x, best - toll - self.lower[y]) {
                if let Some(b) = self.below(y, best - toll - a) {
                    best = a + b + toll;
                }
            }
        }
        self.lower[s] = best;
        if best < cap {
            self.exact[s] = Some(best);
        }
        self.exact[s]
    }
}

#[derive(Clone)]
enum Tree {
    Leaf(usize),
    Join(Box<Tree>, Box<Tree>),
}

impl Tree {
    fn eval(&self, g: &Graph, model: Model) -> (usize, u64) {
        match self {
            Self::Leaf(s) => (*s, 0),
            Self::Join(l, r) => {
                let (x, a) = l.eval(g, model);
                let (y, b) = r.eval(g, model);
                assert!(x & y == 0 && g.crosses(x, y));
                (
                    x | y,
                    a + b + model.toll(g.card[x | y], g.card[x], g.card[y]),
                )
            }
        }
    }

    fn delete(&self, v: usize) -> Option<Self> {
        match self {
            Self::Leaf(u) => (*u != v).then(|| self.clone()),
            Self::Join(l, r) => match (l.delete(v), r.delete(v)) {
                (Some(a), Some(b)) => Some(Self::Join(Box::new(a), Box::new(b))),
                (a, b) => a.or(b),
            },
        }
    }
}

// Independent oracle: merge any adjacent pair of forest components, in BOTH orientations.
fn trees(g: &Graph, s: usize) -> Vec<Tree> {
    fn merge(g: &Graph, forest: &[(usize, Tree)], out: &mut Vec<Tree>) {
        if forest.len() == 1 {
            out.push(forest[0].1.clone());
            return;
        }
        for (i, (x, l)) in forest.iter().enumerate() {
            for (j, (y, r)) in forest.iter().enumerate() {
                if i == j || !g.crosses(*x, *y) {
                    continue;
                }
                let mut next: Vec<_> = forest
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| *k != i && *k != j)
                    .map(|(_, entry)| entry.clone())
                    .collect();
                next.push((x | y, Tree::Join(Box::new(l.clone()), Box::new(r.clone()))));
                merge(g, &next, out);
            }
        }
    }
    let leaves: Vec<_> = (0..g.adj.len())
        .map(|i| 1 << i)
        .filter(|v| s & v != 0)
        .map(|v| (v, Tree::Leaf(v)))
        .collect();
    let mut out = vec![];
    merge(g, &leaves, &mut out);
    out
}

#[test]
fn strict_caps_and_distinct_cherry_match_ordered_forest_oracle() {
    let mut graphs = 0;
    for n in 1..=4 {
        let pairs: Vec<_> = (0..n)
            .flat_map(|u| (u + 1..n).map(move |v| (u, v)))
            .collect();
        for edge_bits in 0..1 << pairs.len() {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| edge_bits & (1 << i) != 0)
                .map(|(_, e)| *e)
                .collect();
            for seed in 0..4 {
                let card = (0..1 << n)
                    .map(|s| match seed {
                        0 => 0,
                        1 => 3,
                        _ => (((s * (13 + seed)) ^ (s * s + seed)) % 11) as u64,
                    })
                    .collect();
                let g = Graph::table(n, &edges, card);
                if !g.connected[(1 << n) - 1] {
                    continue;
                }
                if seed == 0 {
                    graphs += 1;
                }
                for s in 1..1 << n {
                    if !g.connected[s] {
                        continue;
                    }
                    let plans = trees(&g, s);
                    for model in MODELS {
                        let opt = plans.iter().map(|t| t.eval(&g, model).1).min().unwrap();
                        let mut probe = Probe::new(&g, model);
                        assert!(probe.lower[s] <= opt);
                        for cap in [opt.saturating_sub(1), opt, opt + 1, opt, opt + 2] {
                            assert_eq!(
                                probe.below(s, cap),
                                (opt < cap).then_some(opt),
                                "{s:b} {model:?} {cap}"
                            );
                        }
                    }
                }
            }
        }
    }
    assert_eq!(graphs, 44);
}

// Common exact denominator = floor denominator times the product of all edge denominators.
fn product(bases: &[u64], edges: &[(usize, usize, u64, u64)], floor: (u64, u64)) -> Graph {
    let d = edges.iter().map(|e| e.3).product::<u64>();
    let card = (0..1 << bases.len())
        .map(|s| {
            let b: u64 = bases
                .iter()
                .enumerate()
                .filter(|(i, _)| s & (1 << i) != 0)
                .map(|(_, v)| v)
                .product();
            let f: u64 = edges
                .iter()
                .map(|&(i, j, p, q)| {
                    if s & (1 << i) != 0 && s & (1 << j) != 0 {
                        p
                    } else {
                        q
                    }
                })
                .product();
            (b * f * floor.1).max(floor.0 * d)
        })
        .collect();
    Graph::table(
        bases.len(),
        &edges.iter().map(|e| (e.0, e.1)).collect::<Vec<_>>(),
        card,
    )
}

#[test]
fn expanding_pendant_deletion_dominates_every_projected_ordered_tree() {
    // Triangle core plus a genuinely pendant fourth vertex; q=1 or 2, even with zero/floor.
    for core_base in [0, 2] {
        for floor in [(0, 1), (3, 2), (15, 1)] {
            for q in [1, 2] {
                let g = product(
                    &[3, core_base, 4, 2],
                    &[(0, 1, 1, 3), (1, 2, 2, 1), (0, 2, 1, 2), (2, 3, q, 2)],
                    floor,
                );
                for s in 1usize..16 {
                    if s & 12 != 12 || !g.connected[s] {
                        continue;
                    }
                    let lambda = (0..16)
                        .filter(|&u| g.connected[u] && u & 12 == 12)
                        .map(|u| g.card[u])
                        .min()
                        .unwrap();
                    for model in MODELS {
                        // Parent removed by suppression joined {v} to a connected sibling containing p.
                        let dropped = (1..=s)
                            .filter(|&x| x & s == x && x & 8 == 0 && x & 4 != 0 && g.connected[x])
                            .map(|x| model.free(g.card[x | 8], g.card[x], g.card[8]))
                            .min()
                            .unwrap();
                        assert!(dropped >= lambda);
                        for t in trees(&g, s) {
                            let projected = t.delete(8).unwrap();
                            let (old, z) = t.eval(&g, model);
                            let (new, w) = projected.eval(&g, model);
                            assert_eq!((old, new), (s, s ^ 8));
                            assert!(z >= w + dropped);
                            assert!(z + g.card[new] >= w + g.card[old]);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn a_contracting_leaf_can_lower_optimum_already_on_three_vertices() {
    let g = product(&[10, 10, 1], &[(0, 1, 1, 1), (1, 2, 1, 10)], (0, 1));
    for model in MODELS {
        let mut dp = Probe::new(&g, model);
        assert!(dp.below(7, u64::MAX).unwrap() < dp.below(3, u64::MAX).unwrap());
    }
}

#[derive(Clone, Copy)]
enum Spine {
    AccBuild,
    AccProbe,
    Free,
}

fn spine_cost(g: &Graph, model: Model, side: Spine, prefix: usize, blocks: &[usize]) -> u64 {
    let mut s = prefix;
    blocks
        .iter()
        .map(|&v| {
            assert!(s & v == 0 && g.connected[v] && g.crosses(s, v));
            let (x, y, z) = (g.card[s], g.card[v], g.card[s | v]);
            s |= v;
            match side {
                Spine::AccBuild => model.toll(z, x, y),
                Spine::AccProbe => model.toll(z, y, x),
                Spine::Free => model.free(z, x, y),
            }
        })
        .sum()
}

#[test]
fn fixed_accumulated_role_scales_compound_block_swap_difference() {
    // A=[1,2] is a chain; B=[3,4] is one prebuilt bushy side. Its own cost cancels.
    let hash = Model::Oriented { build: 2, probe: 5 };
    for base in [0, 1, 3, 7] {
        for f in [0, 1, 2, 5] {
            let g = product(
                &[base, 3, 2, 5, 4],
                &[(0, 1, 1, 2), (1, 2, 3, 4), (0, 3, f, 3), (3, 4, 2, 5)],
                (0, 1),
            );
            let delta = |m, side| {
                i128::from(spine_cost(&g, m, side, 1, &[2, 4, 24]))
                    - i128::from(spine_cost(&g, m, side, 1, &[24, 2, 4]))
            };
            let d = delta(Model::Output, Spine::Free);
            assert_eq!(delta(hash, Spine::AccBuild), 3 * d);
            assert_eq!(delta(hash, Spine::AccProbe), 6 * d);
        }
    }
}

#[test]
fn free_orientation_reverses_strict_order_as_prefix_size_changes() {
    for (model, bases, f, expected) in [
        (
            Model::Smaller(1),
            [1, 3, 6, 2],
            (2, 3),
            [[19, 20], [38, 37]],
        ),
        (
            Model::Oriented { build: 2, probe: 1 },
            [1, 5, 10, 2],
            (3, 5),
            [[62, 64], [109, 108]],
        ),
    ] {
        let g = product(
            &bases,
            &[(0, 1, 1, 1), (0, 2, f.0, f.1), (0, 3, 1, 1)],
            (0, 1),
        );
        for (i, prefix) in [1, 9].into_iter().enumerate() {
            let ab = spine_cost(&g, model, Spine::Free, prefix, &[2, 4]);
            let ba = spine_cost(&g, model, Spine::Free, prefix, &[4, 2]);
            assert_eq!([ab, ba], expected[i].map(|z| z * f.1));
        }
    }
}

#[test]
fn floor_and_cross_edges_can_break_even_output_asi() {
    // A=[1,2], B=[3]. Floor clips the two competing intermediate trajectories differently.
    for (floor, sums) in [((0, 8), [23, 21]), ((1, 8), [28, 32])] {
        let g = product(
            &[1, 1, 3, 1],
            &[(0, 1, 1, 8), (1, 2, 1, 2), (0, 3, 1, 4)],
            floor,
        );
        let cost = |seq: &[usize]| spine_cost(&g, Model::Output, Spine::Free, 1, seq);
        // Card ticks are 1/512; expected sums have denominator 64.
        assert_eq!([cost(&[2, 4, 8]), cost(&[8, 2, 4])], sums.map(|x| 8 * x));
    }
    // Prefix {0} or {0,3} has the same size, but the latter activates edge 3--1.
    let g = product(
        &[1, 4, 2, 1],
        &[(0, 1, 1, 1), (0, 2, 1, 1), (0, 3, 1, 1), (3, 1, 1, 4)],
        (0, 1),
    );
    let pair = |s| {
        [
            spine_cost(&g, Model::Output, Spine::Free, s, &[2, 4]),
            spine_cost(&g, Model::Output, Spine::Free, s, &[4, 2]),
        ]
    };
    assert_eq!(pair(1), [48, 40]);
    assert_eq!(pair(9), [12, 16]);
}

#[test]
fn free_orientation_decomposes_into_smaller_input_and_symmetric_sum() {
    let g = Graph::table(
        4,
        &[(0, 1), (1, 2), (2, 0), (2, 3)],
        vec![0, 7, 0, 13, 2, 19, 4, 1, 5, 3, 7, 0, 9, 2, 8, 11],
    );
    let leaf_sum: u64 = [1, 2, 4, 8].map(|v| g.card[v]).iter().sum();
    // Free orientation may be chosen locally: flipping the cheaper input to build never changes ancestors.
    fn free_tree(t: &Tree, g: &Graph, m: Model) -> (usize, u64) {
        match t {
            Tree::Leaf(v) => (*v, 0),
            Tree::Join(l, r) => {
                let (x, a) = free_tree(l, g, m);
                let (y, b) = free_tree(r, g, m);
                (x | y, a + b + m.free(g.card[x | y], g.card[x], g.card[y]))
            }
        }
    }
    for t in trees(&g, 15) {
        let out = t.eval(&g, Model::Output).1;
        for (a, b) in [(0, 0), (2, 0), (1, 4), (3, 3), (4, 1)] {
            let m = a.min(b);
            let d = a.max(b) - m;
            let z = free_tree(&t, &g, Model::Oriented { build: a, probe: b }).1;
            let input_min = t.eval(&g, Model::Smaller(1)).1 - out;
            assert_eq!(
                z + m * g.card[15],
                (1 + m) * out + d * input_min + m * leaf_sum
            );
        }
    }
}

#[test]
fn unequal_free_coefficients_admit_a_uniform_reversal_family() {
    for a in 0u64..=4 {
        for b in 0u64..=4 {
            if a == b {
                continue;
            }
            // Effective smaller-input coefficient d/h; take epsilon=min(1,d/h).
            let h = 1 + a.min(b);
            let d = a.abs_diff(b);
            let e = d.min(h);
            let denom = 6 * h;
            let g = product(
                &[1, 3, 6, 2],
                &[(0, 1, 1, 1), (0, 2, 3 * h + e, denom), (0, 3, 1, 1)],
                (0, 1),
            );
            let m = Model::Oriented { build: a, probe: b };
            for (s, delta) in [(1, -i128::from(e)), (9, i128::from(3 * d - 2 * e))] {
                let cost = |seq: &[usize]| i128::from(spine_cost(&g, m, Spine::Free, s, seq));
                assert_eq!(cost(&[2, 4]) - cost(&[4, 2]), delta * i128::from(denom));
            }
        }
    }
}

#[test]
fn one_split_still_needs_orientation_but_not_two_cherry_charges() {
    let g = Graph::table(2, &[(0, 1)], vec![0, 4, 1, 3]);
    let m = Model::Oriented { build: 2, probe: 1 };
    assert_eq!(m.toll(3, 4, 1), 12);
    assert_eq!(m.toll(3, 1, 4), 9);
    assert_eq!(g.cherry_bound(3, m), 9);
    assert_eq!(Probe::new(&g, m).below(3, 10), Some(9));
}

#[test]
fn pairwise_expansion_alone_is_insufficient_for_explicit_tables() {
    let g = Graph::table(3, &[(0, 1), (1, 2)], vec![0, 1, 1, 100, 1, 0, 1, 1]);
    assert!(g.card[6] >= g.card[2]);
    for model in MODELS {
        let mut p = Probe::new(&g, model);
        assert!(p.below(7, u64::MAX).unwrap() < p.below(3, u64::MAX).unwrap());
    }
}

#[test]
fn disjoint_physical_cherries_bound_every_nonlinear_plan() {
    for edges in [
        vec![(0, 1), (0, 2), (0, 3)],
        vec![(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)],
    ] {
        let g = Graph::table(
            4,
            &edges,
            vec![0, 7, 0, 13, 2, 19, 4, 1, 5, 3, 7, 0, 9, 2, 8, 11],
        );
        let plans = trees(&g, 15);
        for m in MODELS {
            let pair = |u: usize, v: usize| {
                let (x, y) = (1usize << u, 1usize << v);
                m.free(g.card[x | y], g.card[x], g.card[y])
            };
            let mut disjoint = Vec::new();
            for &(u, v) in &edges {
                for &(x, y) in &edges {
                    if u != x && u != y && v != x && v != y {
                        disjoint.push(pair(u, v) + pair(x, y));
                    }
                }
            }
            let root = g
                .cuts(15)
                .map(|(x, y)| m.free(g.card[15], g.card[x], g.card[y]))
                .min()
                .unwrap();
            // Four leaves are minimal: a nonlinear plan must have two internal root children here.
            let bushy_opt = plans.iter().filter(|t| matches!(t, Tree::Join(l,r) if matches!(**l,Tree::Join(..)) && matches!(**r,Tree::Join(..)))).map(|t| t.eval(&g,m).1).min();
            assert_eq!(bushy_opt.is_some(), !disjoint.is_empty());
            if let Some(opt) = bushy_opt {
                assert!(root + disjoint.iter().min().unwrap() <= opt);
            }
        }
    }
}

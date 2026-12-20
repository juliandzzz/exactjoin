//! Exact product-oracle DP modulo independent permutations of weighted twins.
//! Membership uses raw, reduced rational labels, never floored support charges.
use super::cardinality::CardinalityOracle;
use super::model::{Graph, JoinTree, Mask, PreparedCase, Rational, SearchDeadline};
use num_bigint::BigUint;
use std::borrow::Borrow;

const MAX_STATES: usize = 8192;
const MAX_TRANSITIONS: usize = 250_000;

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

// Two rows agree off their two diagonals iff transposing the vertices preserves
// every label. This is an equivalence relation: (uv)(vw)(uv) = (uw). Thus a
// whole class is independent or a uniformly weighted clique, and any two
// classes have a constant (possibly absent) edge label between them.
fn partition<O: CardinalityOracle>(case: &PreparedCase<O>) -> Option<Vec<Mask>> {
    let g = &case.graph;
    if let Some(tree) = case.factorized_tree() {
        let rooting = &tree.rooting;
        Some(refine(g, &tree.raw_bases, |u, v| {
            let child = if rooting.parent[u] == v { u } else { v };
            Some(&rooting.parent_edge[child])
        }))
    } else {
        let product = case.cyclic_product()?;
        Some(refine(g, product.bases(), |u, v| product.edge_factor(u, v)))
    }
}

fn refine<'a>(
    g: &Graph,
    bases: &[Rational],
    edge: impl Fn(usize, usize) -> Option<&'a Rational>,
) -> Vec<Mask> {
    // First group equal bases and *structural* twins. This distinguishes a
    // missing edge from a present unit factor (omitted by the cyclic oracle).
    let mut candidates = vec![0; g.n];
    let mut remaining = g.full;
    let mut repeated = 0;
    while remaining != 0 {
        let u = remaining.trailing_zeros() as usize;
        let mut group = 1 << u;
        for v in vertices(remaining & !group) {
            let outside = !((1 << u) | (1 << v));
            if (g.adjacency[u] ^ g.adjacency[v]) & outside == 0 && bases[u] == bases[v] {
                group |= 1 << v;
            }
        }
        for v in vertices(group) {
            candidates[v] = group;
        }
        if group.count_ones() > 1 {
            repeated |= group;
        }
        remaining &= !group;
    }

    // Refine against one column w at a time. Leave pairs involving w alone:
    // their mutual edge is unconstrained, not a diagonal with a fixed label.
    // Flood equal-label components of the current candidate relation. Each
    // successful comparison visits a new vertex for this column; each failure
    // permanently removes a candidate pair. O(n²) comparisons in total.
    for (w, &neighbors) in g.adjacency.iter().enumerate() {
        let mut unseen = neighbors & repeated;
        while unseen != 0 {
            let seed = unseen.trailing_zeros() as usize;
            let label = edge(w, seed);
            let mut group = 1 << seed;
            unseen &= !group;
            let mut frontier = group;
            while frontier != 0 {
                let u = frontier.trailing_zeros() as usize;
                frontier &= frontier - 1;
                for v in vertices(candidates[u] & unseen) {
                    if edge(w, v) == label {
                        unseen &= !(1 << v);
                        group |= 1 << v;
                        frontier |= 1 << v;
                    }
                }
            }
            for v in vertices(group) {
                candidates[v] &= group | (1 << w);
            }
        }
    }
    candidates
}

struct Class {
    stride: usize,
    // prefix[k] is a canonical labeled k-subset, including prefix[0] = ∅.
    prefix: Vec<Mask>,
}

pub(crate) struct Layout {
    classes: Vec<Class>,
    state_space: usize,
    transitions: usize,
}

impl Layout {
    fn new(g: &Graph, partition: &[Mask]) -> Option<Self> {
        let mut classes = Vec::new();
        let mut state_space = 1;
        let mut transitions = 1;
        let mut remaining = g.full;
        while remaining != 0 {
            let group = partition[remaining.trailing_zeros() as usize];
            let m = group.count_ones() as usize;
            let stride = state_space;
            // Prior products are capped, and m ≤ 128.
            state_space *= m + 1;
            transitions *= (m + 1) * (m + 2) / 2;
            if state_space > MAX_STATES || transitions > MAX_TRANSITIONS {
                return None;
            }
            let mut prefix = Vec::with_capacity(m + 1);
            prefix.push(0);
            for v in vertices(group) {
                prefix.push(prefix.last().unwrap() | (1 << v));
            }
            classes.push(Class { stride, prefix });
            remaining &= !group;
        }
        Some(Self {
            classes,
            state_space,
            transitions,
        })
    }

    pub(crate) fn admit<O: CardinalityOracle>(case: &PreparedCase<O>) -> Option<Self> {
        let g = &case.graph;
        if g.n < 3 || case.exact_star_leaf_order().is_some() {
            return None; // Sorted leaves already certify every factorized star.
        }
        let internal = g.adjacency.iter().filter(|a| a.count_ones() > 1).count();
        if case.factorized_tree().is_some() {
            // On a tree only sibling leaves can be twins. Twelve singleton
            // internal classes alone exceed the transition budget (3^12).
            if internal >= 12 {
                return None;
            }
        } else if internal == 3 && internal < g.n {
            // A triangle with direct leaves already has the tiny wing DP.
            return None;
        }
        let partition = partition(case)?;
        if !partition.iter().any(|m| m.count_ones() > 1) {
            return None;
        }
        let layout = Self::new(g, &partition)?;
        // Require at least a factor-two reduction, not just one accidental pair.
        (g.n >= usize::BITS as usize || 2 * layout.state_space <= 1usize << g.n).then_some(layout)
    }

    pub(crate) fn solve<O: CardinalityOracle>(
        &self,
        case: &PreparedCase<O>,
        deadline: &mut SearchDeadline,
        stats: &mut Stats,
    ) -> Result<Option<(BigUint, JoinTree)>, String> {
        stats.classes = self.classes.len();
        stats.state_space = self.state_space;
        stats.transition_bound = self.transitions;
        let mut table = Vec::<Option<Entry>>::with_capacity(self.state_space);
        table.push(None); // Empty support.
        let mut digits = Vec::with_capacity(self.classes.len());
        // The mixed-radix encoding is additive without carries on a split.
        // Every proper subvector has a smaller key, so this is topological.
        for key in 1..self.state_space {
            // A single rational price can outlast the sampled split-loop budget.
            if deadline.reached_now() {
                return Ok(None);
            }
            digits.clear();
            let mut support = 0;
            let mut active = 0;
            for class in &self.classes {
                let k = key / class.stride % class.prefix.len();
                if k > 0 {
                    support |= class.prefix[k];
                    active |= class.prefix[1];
                    digits.push(Digit {
                        stride: class.stride,
                        limit: k,
                        count: 0,
                    });
                }
            }
            if support.count_ones() == 1 {
                table.push(Some(Entry {
                    cost: BigUint::ZERO,
                    left: 0,
                }));
                continue;
            }
            // One representative per active class induces the class graph.
            // A lone repeated class must also have an internal edge.
            let connected = if digits.len() == 1 {
                case.graph.adjacency[active.trailing_zeros() as usize] & support != 0
            } else {
                case.graph.connected(active)
            };
            if !connected {
                table.push(None);
                continue;
            }
            let mut best: Option<Entry> = None;
            let mut left = 0;
            loop {
                next_subvector(&mut digits, &mut left);
                let right = key - left;
                if left > right {
                    break;
                }
                if deadline.expired() {
                    return Ok(None);
                }
                // Every nontrivial cut of a connected parent has a crossing
                // edge: inter-class, or internal to a shared true-twin class.
                if let (Some(a), Some(b)) = (&table[left], &table[right]) {
                    let cost = &a.cost + &b.cost;
                    if best.as_ref().is_none_or(|old| cost < old.cost) {
                        best = Some(Entry { cost, left });
                    }
                    stats.splits += 1;
                }
            }
            let mut entry = best.expect("connected non-singleton admits a spanning-tree cut");
            entry.cost += case.card(support)?.borrow();
            table.push(Some(entry));
            stats.states += 1;
        }
        if deadline.reached_now() {
            return Ok(None);
        }
        let root = self.state_space - 1;
        let mut unused: Vec<_> = self
            .classes
            .iter()
            .map(|c| *c.prefix.last().unwrap())
            .collect();
        let plan = self.reconstruct(root, &table, &mut unused);
        let cost = table.pop().unwrap().expect("connected input").cost;
        Ok(Some((cost, plan)))
    }

    fn reconstruct(&self, key: usize, table: &[Option<Entry>], unused: &mut [Mask]) -> JoinTree {
        let left = table[key].as_ref().expect("connected subplan").left;
        if left == 0 {
            let i = self
                .classes
                .iter()
                .position(|c| c.stride == key)
                .expect("unit vector");
            let v = unused[i].trailing_zeros() as usize;
            unused[i] &= unused[i] - 1;
            return JoinTree::Leaf(v);
        }
        JoinTree::Join(
            Box::new(self.reconstruct(left, table, unused)),
            Box::new(self.reconstruct(key - left, table, unused)),
        )
    }
}

#[derive(Default, serde::Serialize)]
pub(crate) struct Stats {
    classes: usize,
    state_space: usize,
    transition_bound: usize,
    states: usize,
    splits: usize,
}

struct Entry {
    cost: BigUint,
    left: usize,
}

struct Digit {
    stride: usize,
    limit: usize,
    count: usize,
}

// Enumerate exactly ∏(kᵢ+1) subvectors, stopping at the unordered midpoint.
fn next_subvector(digits: &mut [Digit], key: &mut usize) {
    for digit in digits {
        if digit.count < digit.limit {
            digit.count += 1;
            *key += digit.stride;
            return;
        }
        *key -= digit.limit * digit.stride;
        digit.count = 0;
    }
    unreachable!("caller stops no later than the parent vector");
}

#[cfg(test)]
mod tests {
    use super::super::dpccp::run_dpccp;
    use super::super::execute::run_one_inner;
    use super::super::model::{validate_plan, InputCase, PreparedInput};
    use super::*;
    use std::time::{Duration, Instant};

    fn input(
        bases: Vec<&str>,
        edge: impl Fn(usize, usize) -> Option<&'static str>,
        floor: &str,
    ) -> InputCase<'static> {
        let n = bases.len();
        let mut edges = Vec::new();
        let mut factors = Vec::new();
        for u in 0..n {
            for v in 0..u {
                if let Some(f) = edge(u, v) {
                    edges.push([u, v]);
                    factors.push(f.into());
                }
            }
        }
        InputCase {
            name: "blowup".into(),
            n,
            m: edges.len(),
            edges,
            base_cards: Some(bases.into_iter().map(String::from).collect()),
            edge_selectivities: Some(factors),
            card_floor: Some(floor.into()),
            ..InputCase::default()
        }
    }

    fn differential(raw: InputCase<'_>) {
        let n = raw.n;
        let bases: Vec<_> = raw
            .base_cards
            .as_ref()
            .unwrap()
            .iter()
            .map(|s| Rational::parse(s).unwrap())
            .collect();
        let mut matrix = vec![vec![None; n]; n];
        for (&[u, v], f) in raw
            .edges
            .iter()
            .zip(raw.edge_selectivities.as_ref().unwrap())
        {
            matrix[u][v] = Some(Rational::parse(f).unwrap());
            matrix[v][u] = matrix[u][v].clone();
        }
        let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
            unreachable!()
        };
        // Independent cubic specification: test both directions of maximal
        // class membership, not just cost equality (floors can hide errors).
        let classes = partition(&case).unwrap();
        for u in 0..n {
            for v in 0..n {
                let twins = bases[u] == bases[v]
                    && (0..n).all(|w| w == u || w == v || matrix[u][w] == matrix[v][w]);
                assert_eq!(classes[u] & (1 << v) != 0, twins, "{u} vs {v}: {matrix:?}");
            }
        }

        // Exercise the quotient itself even on inputs where a cheaper
        // specialization (e.g. the sorted-star certificate) wins dispatch.
        let layout = Layout::new(&case.graph, &classes).unwrap();
        let mut deadline = SearchDeadline::new(Instant::now(), None);
        let mut stats = Stats::default();
        let (cost, plan) = layout
            .solve(&case, &mut deadline, &mut stats)
            .unwrap()
            .unwrap();
        assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
        let exact = run_dpccp(&case, None, false, false, false).unwrap();
        assert_eq!(
            case.original_value(&cost).to_string_exact(),
            exact["value"],
            "{matrix:?}"
        );
        assert!(stats.splits <= stats.transition_bound);
    }

    #[test]
    fn every_binary_edge_labelling_of_k5_matches_dpccp() {
        // All rows have the same neighbors and base. In particular a pair can
        // be twins even if its own mutual label occurs nowhere else.
        for labels in 0u16..1 << 10 {
            differential(input(
                vec!["3/2"; 5],
                |u, v| {
                    let bit = u * (u - 1) / 2 + v;
                    Some(if labels & (1 << bit) == 0 { "1" } else { "2/3" })
                },
                "1",
            ));
        }
    }

    #[test]
    fn random_blowups_match_pairwise_classes_and_dpccp() {
        const LABELS: [&str; 7] = ["0", "1/5", "1/2", "1", "1.5", "2", "7/3"];
        let mut seed = 0x103b_7fa1_87e2_4671_u64;
        let mut draw = |bound: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % bound
        };
        for sample in 0..96 {
            let r = 2 + draw(3);
            let n = r + 2 + draw(8 - r);
            let mut color: Vec<_> = (0..r).chain((r..n).map(|_| draw(r))).collect();
            for v in 1..n {
                color.swap(v, draw(v + 1));
            }
            let bases: Vec<_> = (0..r).map(|_| LABELS[draw(LABELS.len())]).collect();
            let mut factors = vec![vec![None; r]; r];
            for i in 0..r {
                if draw(2) == 1 {
                    factors[i][i] = Some(LABELS[draw(LABELS.len())]);
                }
                for j in 0..i {
                    let adjacent = match sample % 4 {
                        0 => true,                                 // clique
                        1 => j + 1 == i,                           // path
                        2 => j + 1 == i || (j == 0 && i + 1 == r), // cycle
                        _ => j + 1 == i || draw(2) == 1,
                    };
                    if adjacent {
                        factors[i][j] = Some(LABELS[draw(LABELS.len())]);
                        factors[j][i] = factors[i][j];
                    }
                }
            }
            for floor in ["0", "1"] {
                differential(input(
                    color.iter().map(|&i| bases[i]).collect(),
                    |u, v| factors[color[u]][color[v]],
                    floor,
                ));
            }
        }
    }

    #[test]
    fn exact_labels_distinguish_tiny_perturbations_even_at_zero_base() {
        for floor in ["0", "1", "13/7"] {
            // Root 0 is a leaf. Equal zero multipliers must not erase the
            // distinction between raw, unequal edge labels.
            differential(input(
                vec!["0", "0", "0", "2", "6/3", "2.000000000000000001", "3"],
                |u, v| {
                    (u == 6).then_some(match v {
                        0 => "1/2",
                        1 => "0.5",
                        2 => "0.500000000000000001",
                        _ => "0",
                    })
                },
                floor,
            ));
            // One structural clique, several true-twin classes. Only the
            // exceptional edge endpoints may ignore that edge in comparison.
            differential(input(
                vec!["5/3"; 8],
                |u, v| {
                    Some(match (u, v) {
                        (7, 0) => "1.000000000000000001",
                        (6, 2) | (6, 1) | (2, 1) => "0",
                        (5, 4) => "1/2",
                        _ => "1",
                    })
                },
                floor,
            ));
            differential(input(
                vec!["2"; 8],
                |u, v| (u % 2 != v % 2).then_some("1"),
                floor,
            ));
        }
    }

    #[test]
    fn guard_rejects_weak_symmetry_and_excess_work() {
        for sizes in [&[1, 1, 1, 1][..], &[2, 1, 1], &[8, 8, 8, 8], &[20, 20, 20]] {
            let mut bases = Vec::new();
            for (i, &m) in sizes.iter().enumerate() {
                bases.extend(std::iter::repeat_n(["1", "2", "3", "4"][i], m));
            }
            let PreparedInput::Factorized(case) =
                PreparedInput::prepare(input(bases, |_, _| Some("1"), "1")).unwrap()
            else {
                unreachable!()
            };
            assert!(Layout::admit(&case).is_none());
        }
    }

    #[test]
    fn expensive_rational_states_respect_an_expired_budget_between_polls() {
        let mut bases = vec!["1"; 12];
        bases[0] = "2";
        let raw = input(bases, |_, _| Some("1e-300"), "1");
        let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
            unreachable!()
        };
        let layout = Layout::admit(&case).unwrap();
        assert_eq!(layout.state_space, 24);
        // Consume the initial sampled poll. This entire DP can fit before
        // the next sample, despite the large cost of exact products.
        let mut deadline = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
        assert!(deadline.expired());
        let result = layout
            .solve(&case, &mut deadline, &mut Stats::default())
            .unwrap();
        assert!(result.is_none());
    }

    #[test]
    fn exact_auto_handles_the_top_bit_and_expired_budget() {
        let n = Mask::BITS as usize;
        let raw = input(vec!["1"; n], |u, v| (u >= 2 && v < 2).then_some("1"), "7/3");
        let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
            unreachable!()
        };
        let mut options = crate::parse_options(
            ["--input", "-", "--instrument"]
                .map(str::to_owned)
                .into_iter(),
        )
        .unwrap();
        let row = run_one_inner(&case, &options).unwrap().pop().unwrap();
        assert_eq!(row["dispatch_engine"], "weighted-twin");
        assert_eq!(row["plan_valid"], true);
        assert_eq!(
            row["value"],
            case.original_value(&(&case.scale * (n - 1) * 7u8 / 3u8))
                .to_string_exact()
        );
        assert_eq!(row["stats"]["state_space"], 3 * (n - 1));
        assert_eq!(row["stats"]["states"], 2 * (n - 2));
        options.timeout = Some(Duration::ZERO);
        let stopped = run_one_inner(&case, &options).unwrap().pop().unwrap();
        assert_eq!(stopped["status"], "timeout");
        assert!(stopped["plan"].is_null());
    }

    #[test]
    fn uniform_clique_matches_dpccp_on_all_regimes() {
        let opts = crate::parse_options(
            ["--input", "-", "--instrument"]
                .map(str::to_owned)
                .into_iter(),
        )
        .unwrap();
        for n in 3..=12 {
            for (b, f) in [
                ("3/2", "1/4"),
                ("2/5", "3"),
                ("7/3", "1"),
                ("5", "0"),
                ("0", "3/2"),
            ] {
                for floor in ["0", "1"] {
                    let raw = input(vec![b; n], |_, _| Some(f), floor);
                    let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
                        unreachable!()
                    };
                    let exact = run_dpccp(&case, None, false, false, false).unwrap();
                    let result = run_one_inner(&case, &opts).unwrap().pop().unwrap();
                    assert_eq!(result["dispatch_engine"], "weighted-twin");
                    assert_eq!(result["plan_valid"], true);
                    assert_eq!(result["stats"]["classes"], 1);
                    assert_eq!(result["stats"]["splits"], n * n / 4);
                    assert_eq!(
                        result["value"], exact["value"],
                        "n={n} b={b} f={f} F={floor}"
                    );
                }
            }
        }
    }

    #[test]
    fn wide_uniform_clique_floor_and_expired_budget() {
        let n = Mask::BITS as usize;
        let raw = input(vec!["1/3"; n], |_, _| Some("1/2"), "5/7");
        let PreparedInput::Factorized(case) = PreparedInput::prepare(raw).unwrap() else {
            unreachable!()
        };
        let mut opts = crate::parse_options(["--input", "-", "--instrument"].map(str::to_owned).into_iter()).unwrap();
        let result = run_one_inner(&case, &opts).unwrap().pop().unwrap();
        assert_eq!(result["dispatch_engine"], "weighted-twin");
        assert_eq!(result["plan_valid"], true);
        assert_eq!(result["stats"]["classes"], 1);
        assert_eq!(
            result["value"],
            case.original_value(&(&case.scale * (n - 1) * 5u8 / 7u8))
                .to_string_exact()
        );
        opts.timeout = Some(Duration::ZERO);
        let stopped = run_one_inner(&case, &opts).unwrap().pop().unwrap();
        assert_eq!(stopped["status"], "timeout");
        assert!(stopped["plan"].is_null());
    }
}

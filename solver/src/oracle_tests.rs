use std::time::Duration;

use num_bigint::BigUint;
use serde_json::{json, Value};

use super::cardinality::{CardinalityOracle, FactorizedOracle};
use super::execute::run_one;
use super::model::{
    exact_result_fields, full_mask, validate_plan, InputCase, JoinTree, Mask, PreparedCase,
    PreparedInput,
};
use super::strong_bounds;
use crate::bnb_config::{SupportBnbConfig, BUSHY_IKKBZ};
use crate::search_modes::{SupportStateMode, TieOrder};
use crate::{parse_bushy_features, parse_options, run_request, Options};

const WIDE_SIZES: [usize; 6] = [64, 65, 70, 80, 100, 128];

const ALGORITHMS: [&str; 9] = [
    "dpccp",
    "bf-bitmap",
    "bf-bitmap-desc-size",
    "partition-bu0",
    "partition-td0",
    "partition-tdsum",
    "support-bnb",
    "support-bnb-plain",
    "bushy-ikkbz",
];

fn solve(input: &Value, algorithm: &str, instrument: bool) -> Value {
    solve_using(input, algorithm, instrument, BUSHY_IKKBZ)
}

fn solve_using(
    input: &Value,
    algorithm: &str,
    instrument: bool,
    config: SupportBnbConfig,
) -> Value {
    let request = json!({"cases": [input]});
    let opts = Options {
        input: "-".into(),
        case_name: None,
        algorithm: algorithm.to_string(),
        mt_eps: None,
        early_stop: true,
        timeout: Some(Duration::from_secs(5)),
        bushy_config: config,
        trace: false,
        trace_limit: 0,
        capture_pairs: false,
        capture_supports: false,
        instrument,
        phase_counters: false,
        support_state_mode: SupportStateMode::Dense,
        tie_order: TieOrder::Fifo,
    };
    let out = run_request(&serde_json::to_vec(&request).unwrap(), &opts, 0).unwrap();
    let result = out["results"][0].clone();
    assert_eq!(result["status"], "optimal", "{algorithm}: {result}");
    assert_eq!(result["plan_valid"], true);
    result
}

#[test]
fn factorized_inputs_match_precomputed_tables_exactly_across_all_algorithms() {
    // The string encodings on the factorized side are independent of these fixture ratios.
    let base_specs = [
        ("1.5e0", 3, 2),
        ("2/3", 2, 3),
        (".125", 1, 8),
        ("8e+0", 8, 1),
        ("1000", 1000, 1),
        ("7/5", 7, 5),
        ("2E-3", 1, 500),
    ];
    let edge_specs = [("0.25", 1, 4), ("3/7", 3, 7), ("1e-2", 1, 100), ("0", 0, 1)];
    for n in 3..=7 {
        let mut edges = (1..n).rev().map(|u| [u, u - 1]).collect::<Vec<_>>();
        if n > 3 {
            edges.push([0, n - 1]);
        }
        let bases = &base_specs[..n];
        let edge_factors = (0..edges.len())
            .map(|i| edge_specs[i % edge_specs.len()])
            .collect::<Vec<_>>();
        let floor = (n % 2 == 0).then_some(("3e-4", 3, 10_000));
        assert_modes_agree(n, &edges, bases, &edge_factors, floor);
    }
    // A dyadic/integer fixture, including a non-unit rational floor.
    assert_modes_agree(
        4,
        &[[1, 0], [1, 2], [3, 2]],
        &[("2", 2, 1), ("8", 8, 1), ("1/2", 1, 2), ("4", 4, 1)],
        &[("1/8", 1, 8), ("2", 2, 1), ("0.25", 1, 4)],
        Some(("1/4", 1, 4)),
    );
}

fn assert_modes_agree(
    n: usize,
    edges: &[[usize; 2]],
    bases: &[(&str, u128, u128)],
    factors: &[(&str, u128, u128)],
    floor: Option<(&str, u128, u128)>,
) {
    let common = json!({"name": "fixture", "n": n, "m": edges.len(), "edges": edges});
    let mut factorized = common.clone();
    factorized["base_cards"] = json!(bases.iter().map(|row| row.0).collect::<Vec<_>>());
    factorized["edge_selectivities"] = json!(factors.iter().map(|row| row.0).collect::<Vec<_>>());
    factorized["card_floor"] = json!(floor.map(|row| row.0));

    let mut table = common;
    let mut cards = serde_json::Map::new();
    for support in 1..=full_mask(n) {
        if !is_connected(support, edges) {
            continue;
        }
        let included = |u: usize| support & (Mask::from(1u8) << u) != 0;
        let (mut num, mut den) = (1, 1);
        for (u, &(_, p, q)) in bases.iter().enumerate() {
            if included(u) {
                num *= p;
                den *= q;
            }
        }
        for (&[u, v], &(_, p, q)) in edges.iter().zip(factors) {
            if included(u) && included(v) {
                num *= p;
                den *= q;
            }
        }
        if let Some((_, p, q)) = floor {
            if num * q < p * den {
                (num, den) = (p, q);
            }
        }
        cards.insert(support.to_string(), json!(format!("{num}/{den}")));
    }
    table["connected_support_count"] = json!(cards.len());
    table["cards"] = json!(cards);
    // Check each support, not just those selected by the winning plans.
    let table_json = table.to_string();
    let exact = match PreparedInput::prepare(serde_json::from_str(&table_json).unwrap()).unwrap() {
        PreparedInput::Table(case) => case,
        _ => unreachable!(),
    };
    let factorized_json = factorized.to_string();
    let ondemand =
        match PreparedInput::prepare(serde_json::from_str(&factorized_json).unwrap()).unwrap() {
            PreparedInput::Factorized(case) => case,
            _ => unreachable!(),
        };
    assert_eq!(ondemand.cardinality_rows(), 0);
    for support in table["cards"].as_object().unwrap().keys() {
        let support = support.parse().unwrap();
        assert_eq!(
            exact.original_value(exact.card(support).unwrap()),
            ondemand.original_value(&ondemand.card(support).unwrap())
        );
    }
    let mut optimum = None;
    for algorithm in ALGORITHMS {
        let explicit = solve(&table, algorithm, true);
        let product = solve(&factorized, algorithm, true);
        assert_eq!(explicit["cardinality_mode"], "exact-table");
        assert_eq!(product["cardinality_mode"], "factorized-exact");
        assert_eq!(
            product["value"], explicit["value"],
            "{n} relations, {algorithm}"
        );
        assert_eq!(
            *optimum.get_or_insert_with(|| product["value"].clone()),
            product["value"]
        );
        let count = |output: &Value| {
            let counters = if algorithm == "dpccp" {
                output
            } else {
                &output["stats"]
            };
            let legacy_key = if algorithm.starts_with("partition-") || algorithm.starts_with("support-") || algorithm == "bushy-ikkbz" {
                "cardinality_value_queries"
            } else {
                "cardinality_evaluations"
            };
            assert_eq!(counters["cardinality_oracle_calls"], counters[legacy_key]);
            counters["cardinality_oracle_calls"].as_u64().unwrap()
        };
        assert!(count(&product) > 0);
        if algorithm == "bushy-ikkbz" {
            assert!(count(&product) > 0);
        } else if algorithm == "support-bnb" {
            assert!(
                count(&product) <= count(&explicit),
                "{n} relations, {algorithm}"
            );
        } else {
            assert_eq!(
                count(&product),
                count(&explicit),
                "{n} relations, {algorithm}"
            );
        }
    }
}

fn is_connected(support: Mask, edges: &[[usize; 2]]) -> bool {
    let mut reached = support & support.wrapping_neg();
    loop {
        let previous = reached;
        for &[u, v] in edges {
            let pair: Mask = (1 << u) | (1 << v);
            if pair & support == pair && pair & reached != 0 {
                reached |= pair;
            }
        }
        if reached == previous {
            return reached == support;
        }
    }
}

#[test]
fn wide_zero_path_reconstructs_high_bit_cherry_and_captures_exact_masks() {
    for n in [65, 128] {
        let labels = wide_labels(n);
        let edges = path_edges(&labels);
        let mut factors = vec!["1"; n - 1];
        factors[0] = "0";
        let case = prepare_factorized(json!({
            "name": format!("zero-path-{n}"), "n": n, "m": edges.len(), "edges": edges,
            "base_cards": vec!["1"; n], "edge_selectivities": factors,
            "connected_support_count": n * (n + 1) / 2,
        }));
        let high: Mask = 1 << labels[0];
        let low: Mask = 1 << labels[1];
        let pair: Value = format!("[{low},{high}]").parse().unwrap();
        let joined: Value = (low | high).to_string().parse().unwrap();
        let full: Value = case.graph.full.to_string().parse().unwrap();
        // Only intervals are connected. The optimum is zero and every join
        // must contain the first edge, forcing that edge to be the cherry.
        let algorithms: &[_] = if n == 128 {
            &[
                "dpccp",
                "bf-bitmap-desc-size",
                "partition-bu0",
                "partition-tdsum",
                "support-bnb",
                "support-bnb-plain",
                "bushy-ikkbz",
            ]
        } else {
            &["dpccp"]
        };
        for &algorithm in algorithms {
            let capture_pairs =
                (algorithm == "dpccp" && n == 65) || algorithm == "bf-bitmap-desc-size";
            let capture_supports = matches!(algorithm, "dpccp" | "bf-bitmap-desc-size");
            let mut opts = wide_options(algorithm, &[]);
            opts.support_state_mode = SupportStateMode::Dense;
            opts.capture_supports = capture_supports;
            opts.capture_pairs = capture_pairs;
            let result = &run_one(&case, &opts).unwrap()[0];
            let tree = assert_wide_plan(&case, result, 0, 0);
            assert!(
                has_cherry(&tree, labels[0], labels[1]),
                "{} ({algorithm})",
                case.name
            );
            if capture_supports {
                let supports = result["connected_supports"].as_array().unwrap();
                assert!(
                    supports.contains(&joined),
                    "{} ({algorithm}): missing {joined}",
                    case.name
                );
                assert!(
                    supports.contains(&full),
                    "{} ({algorithm}): missing {full}",
                    case.name
                );
            }
            if capture_pairs {
                assert!(
                    result["generated_pairs"]
                        .as_array()
                        .unwrap()
                        .contains(&pair),
                    "{} ({algorithm}): missing {pair}",
                    case.name,
                );
            }
            if algorithm == "bf-bitmap-desc-size" {
                assert_eq!(result["support_state_backend"], "hashmap");
                assert_eq!(
                    result["support_state_fallback_reason"],
                    "unsupported_relation_count"
                );
            }
        }
    }
}

#[test]
fn rejects_partial_ambiguous_or_invalid_factorized_models() {
    let common = json!({"name": "bad", "n": 2, "m": 1, "edges": [[0, 1]]});
    for (fields, diagnostic) in [
        (json!({}), "requires cards or a factorized"),
        (
            json!({"base_cards": ["1", "1"]}),
            "requires edge_selectivities",
        ),
        (json!({"edge_selectivities": ["1"]}), "requires base_cards"),
        (
            json!({"base_cards": ["1"], "edge_selectivities": ["1"]}),
            "expected 2",
        ),
        (
            json!({"base_cards": ["1", "1"], "edge_selectivities": []}),
            "expected 1",
        ),
        (
            json!({"base_cards": ["1", "NaN"], "edge_selectivities": ["1"]}),
            "base_cards[1]",
        ),
        (
            json!({"base_cards": ["1", "1"], "edge_selectivities": ["1/0"]}),
            "denominator must be positive",
        ),
        (
            json!({"base_cards": ["1", "1"], "edge_selectivities": ["-1"]}),
            "negative cardinality",
        ),
        (
            json!({"base_cards": ["1", "1"], "edge_selectivities": ["1"], "card_floor": "inf"}),
            "card_floor",
        ),
        (
            json!({"base_cards": ["1", "1"], "edge_selectivities": ["1"], "cards": {"3": "1"}}),
            "supplies both",
        ),
    ] {
        let mut input = common.clone();
        input
            .as_object_mut()
            .unwrap()
            .extend(fields.as_object().unwrap().clone());
        let request = input.to_string();
        let problem = PreparedInput::prepare(serde_json::from_str(&request).unwrap())
            .err()
            .unwrap();
        assert!(
            problem.contains(diagnostic),
            "expected {diagnostic:?} in {problem:?}"
        );
    }
}

#[test]
fn scientific_magnitude_and_floor_remain_exact() {
    let input = json!({"name": "exponents", "n": 2, "m": 1, "edges": [[0, 1]],
                      "base_cards": ["1e-500", "1E+401"], "edge_selectivities": ["1e99"],
                      "card_floor": "201/200"});
    assert_eq!(solve(&input, "dpccp", false)["value"], "201/200");
    let mut raw = input;
    raw["card_floor"] = Value::Null;
    assert_eq!(solve(&raw, "dpccp", false)["value"], "1");
}

#[test]
fn factorized_search_preserves_differences_below_f64_precision() {
    let input = json!({"name": "close", "n": 3, "m": 2, "edges": [[0, 1], [1, 2]],
                      "base_cards": ["1", "1", "1"],
                      "edge_selectivities": ["1.0000000000000000001", "1.0000000000000000002"]});
    for algorithm in ALGORITHMS {
        assert_eq!(
            solve(&input, algorithm, false)["normalized_value"],
            "10000000000000000001/10000000000000000000"
        );
    }
}

#[test]
fn support_bnb_matches_dpccp_across_randomized_tables_and_factorized_graphs() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0
        }
        fn usize(&mut self, bound: usize) -> usize {
            (self.next() as usize) % bound
        }
    }
    let mut rng = Rng(0x5EED_B1B0_2026);
    for n in 3..=7 {
        for trial in 0..80 {
            let mut order: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = rng.usize(i + 1);
                order.swap(i, j);
            }
            let mut edges = Vec::new();
            for i in 1..n {
                let p = if trial % 5 == 0 { 0 } else { rng.usize(i) };
                let (u, v) = (order[p], order[i]);
                edges.push(if u < v { [u, v] } else { [v, u] });
            }
            if trial % 3 != 0 {
                for u in 0..n {
                    for v in (u + 1)..n {
                        if !edges.contains(&[u, v]) && rng.usize(4) == 0 {
                            edges.push([u, v]);
                        }
                    }
                }
            }
            let mut cards = serde_json::Map::new();
            for mask in 1..=full_mask(n) {
                if !is_connected(mask, &edges) {
                    continue;
                }
                let num = match rng.usize(10) {
                    0 => 0,
                    1 => 1,
                    _ => rng.usize(25),
                };
                let den = [1, 2, 3, 4, 5][rng.usize(5)];
                cards.insert(mask.to_string(), json!(format!("{num}/{den}")));
            }
            let table_case = json!({
                "name": format!("rand-table-n{n}-{trial}"),
                "n": n, "m": edges.len(), "edges": edges,
                "connected_support_count": cards.len(), "cards": cards,
            });
            let dp_t = solve(&table_case, "dpccp", false);
            let bnb_t = solve(&table_case, "support-bnb", false);
            let plain_t = solve(&table_case, "support-bnb-plain", false);
            assert_eq!(bnb_t["value"], dp_t["value"], "table n={n} trial={trial}");
            assert_eq!(plain_t["value"], dp_t["value"], "table-plain n={n} trial={trial}");
            let ik_t = solve(&table_case, "bushy-ikkbz", false);
            assert_eq!(ik_t["value"], dp_t["value"], "table-ikkbz n={n} trial={trial}");
            assert_eq!(
                solve(&table_case, "cyclic-bnb", false)["value"], dp_t["value"],
                "table-cyclic n={n} trial={trial}"
            );

            let bases: Vec<String> = (0..n)
                .map(|_| format!("{}/{}", rng.usize(12), [1, 2, 3, 5][rng.usize(4)]))
                .collect();
            let sels: Vec<String> = (0..edges.len())
                .map(|_| format!("{}/{}", rng.usize(8), [1, 2, 4, 7][rng.usize(4)]))
                .collect();
            let floor = (trial % 2 == 0).then(|| format!("{}/{}", rng.usize(5), [1, 2, 3][rng.usize(3)]));
            let fact_case = json!({
                "name": format!("rand-fact-n{n}-{trial}"),
                "n": n, "m": edges.len(), "edges": edges,
                "base_cards": bases, "edge_selectivities": sels, "card_floor": floor,
            });
            let dp_f = solve(&fact_case, "dpccp", false);
            let bnb_f = solve(&fact_case, "support-bnb", false);
            let plain_f = solve(&fact_case, "support-bnb-plain", false);
            assert_eq!(bnb_f["value"], dp_f["value"], "fact n={n} trial={trial}");
            assert_eq!(plain_f["value"], dp_f["value"], "fact-plain n={n} trial={trial}");
            let ik_f = solve_using(&fact_case, "bushy-ikkbz", false,
                parse_bushy_features("abcdfg").unwrap());
            assert_eq!(ik_f["value"], dp_f["value"], "fact-ikkbz n={n} trial={trial}");
            assert_eq!(
                solve(&fact_case, "cyclic-bnb", false)["value"], dp_f["value"],
                "product-cyclic n={n} trial={trial}"
            );
        }
    }
}

#[test]
fn wide_stars_use_exact_certificate_with_zero_expansion_and_floor() {
    for n in WIDE_SIZES {
        let center = n - 1;
        let zero_leaf = wide_labels(n)[1];
        let edges: Vec<_> = (0..center).map(|v| [v, center]).collect();
        let mut bases = vec!["10"; n];
        bases[center] = "1000";
        let mut factors = vec!["1/10"; center];
        factors[zero_leaf] = "0";
        factors[42] = "5/2";
        let case = prepare_factorized(json!({
            "name": format!("star-{n}"), "n": n, "m": edges.len(), "edges": edges,
            "base_cards": bases, "edge_selectivities": factors, "card_floor": "1/2",
        }));
        for algorithm in ["support-bnb", "bushy-ikkbz"] {
            let opts = wide_options(algorithm, &[]);
            let result = &run_one(&case, &opts).unwrap()[0];
            // Starting with the zero edge attains the floor at every join.
            let tree = assert_wide_plan(&case, result, n - 1, 1);
            assert!(
                has_cherry(&tree, center, zero_leaf),
                "{} ({algorithm})",
                case.name
            );
            assert_eq!(result["stats"]["star_certificate_used"], true);
            assert_eq!(result["stats"]["cardinality_oracle_calls"], n - 1);
            assert_eq!(result["stats"]["probes"], 0);
        }
    }
}

#[test]
fn wide_paths_certify_the_exact_weighted_leaf_optimum() {
    for n in WIDE_SIZES {
        check_weighted_leaf_tree(n, n, "path");
    }
}

#[test]
fn wide_comb_certifies_without_enumerating_connected_subsets() {
    check_weighted_leaf_tree(128, 65, "comb");
}

fn check_weighted_leaf_tree(n: usize, spine_len: usize, shape: &str) {
    let labels = wide_labels(n);
    let expensive = labels[0];
    let mut edges = path_edges(&labels[..spine_len]);
    edges.extend(
        labels[spine_len..]
            .iter()
            .zip(&labels[1..spine_len])
            .map(|(&v, &u)| [u, v]),
    );
    let mut bases = vec!["1"; n];
    bases[expensive] = "3/2";
    let case = prepare_factorized(json!({
        "name": format!("weighted-leaf-{shape}-{n}"), "n": n, "m": edges.len(), "edges": edges,
        "base_cards": bases, "edge_selectivities": vec!["1"; edges.len()],
    }));
    for shape_bound in [false, true] {
        let flags: &[_] = if shape_bound {
            &["--shape-bound", "--max-probes", "0"]
        } else if spine_len < n {
            &["--max-probes", "1"]
        } else {
            &[]
        };
        let opts = wide_options("bushy-ikkbz", flags);
        let result = &run_one(&case, &opts).unwrap()[0];
        // Each proper join costs at least 1, and removing the weighted leaf
        // leaves a tree. Joining it last attains the bound n - 2 + 3/2.
        let plan = assert_wide_plan(&case, result, 2 * (n - 2) + 3, 3);
        let JoinTree::Join(left, right) = plan else {
            panic!("{}: missing root join", case.name);
        };
        assert!(*left == JoinTree::Leaf(expensive) || *right == JoinTree::Leaf(expensive));
        assert_eq!(result["stats"]["expanded_supports"], 0);
        assert_eq!(result["stats"]["shape_bound_used"], shape_bound);
        if shape_bound {
            assert_eq!(
                result["stats"]["shape_bound_root_proper"],
                (n - 2).to_string()
            );
        }
    }
}

#[test]
fn rejects_factorized_input_with_129_relations() {
    let n = 129;
    let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
    let request = json!({"cases": [{
        "name": "too-wide", "n": n, "m": edges.len(), "edges": edges,
        "base_cards": vec!["1"; n], "edge_selectivities": vec!["1"; n - 1],
    }]});
    let error = run_request(
        &serde_json::to_vec(&request).unwrap(),
        &wide_options("bushy-ikkbz", &[]),
        0,
    )
    .unwrap_err();
    assert!(
        error.contains("n=129") && error.contains("128 relations"),
        "{error}"
    );
}

fn wide_labels(n: usize) -> Vec<usize> {
    // Put the word-boundary labels next to the top bit, not all at one end
    // of an otherwise label-ordered sequence.
    let boundary = [n - 1, 63, 64];
    let mut labels = Vec::with_capacity(n);
    for v in boundary {
        if v < n && !labels.contains(&v) {
            labels.push(v);
        }
    }
    labels.extend((0..n).filter(|v| !boundary.contains(v)));
    labels
}

fn path_edges(labels: &[usize]) -> Vec<[usize; 2]> {
    labels.windows(2).map(|pair| [pair[0], pair[1]]).collect()
}

fn prepare_factorized(input: Value) -> PreparedCase<FactorizedOracle> {
    let encoded = input.to_string();
    match PreparedInput::prepare(serde_json::from_str(&encoded).unwrap()).unwrap() {
        PreparedInput::Factorized(case) => case,
        PreparedInput::Table(_) => panic!("expected a factorized fixture"),
    }
}

fn wide_options(algorithm: &str, flags: &[&str]) -> Options {
    parse_options(
        ["--input", "-", "--algorithm", algorithm, "--instrument"]
            .into_iter()
            .chain(flags.iter().copied())
            .map(str::to_owned),
    )
    .unwrap()
}

fn assert_wide_plan(
    case: &PreparedCase<FactorizedOracle>,
    result: &Value,
    twice_optimum: usize,
    twice_root: usize,
) -> JoinTree {
    let algorithm = &result["algorithm"];
    assert_eq!(
        result["status"], "optimal",
        "{} ({algorithm}): {}",
        case.name, result["stats"]
    );
    assert_eq!(result["optimal"], true);
    assert_eq!(result["plan_valid"], true);
    let plan = decode_plan(&result["plan"]);
    let verified = validate_plan(case, &plan).unwrap();
    assert_eq!(
        verified.root_mask,
        Mask::MAX >> (Mask::BITS as usize - case.graph.n)
    );
    assert_eq!(verified.internal_nodes, case.graph.n - 1);
    assert_eq!(result["plan_internal_nodes"], verified.internal_nodes);
    assert_eq!(
        &verified.scaled_cost * 2u8,
        &case.scale * BigUint::from(twice_optimum),
        "{} ({algorithm}): optimum",
        case.name,
    );
    let root_cost = case.card(case.graph.full).unwrap();
    assert_eq!(&root_cost * 2u8, &case.scale * BigUint::from(twice_root));
    let (_, value) = exact_result_fields(case, &verified.scaled_cost);
    let (_, normalized) = exact_result_fields(case, &(&verified.scaled_cost - &root_cost));
    let (_, root_cardinality) = exact_result_fields(case, &root_cost);
    assert_eq!(result["value"], value);
    assert_eq!(result["normalized_value"], normalized);
    if algorithm != "corrected-csg-cmp-dpccp" {
        assert_eq!(result["root_cardinality"], root_cardinality);
    }
    plan
}

fn decode_plan(value: &Value) -> JoinTree {
    match value.as_array().map(Vec::as_slice) {
        Some([left, right]) => {
            JoinTree::Join(Box::new(decode_plan(left)), Box::new(decode_plan(right)))
        }
        None => JoinTree::Leaf(usize::try_from(value.as_u64().unwrap()).unwrap()),
        _ => panic!("invalid binary join: {value}"),
    }
}

fn has_cherry(plan: &JoinTree, u: usize, v: usize) -> bool {
    match plan {
        JoinTree::Leaf(_) => false,
        JoinTree::Join(left, right) => match (&**left, &**right) {
            (JoinTree::Leaf(a), JoinTree::Leaf(b)) => (*a == u && *b == v) || (*a == v && *b == u),
            _ => has_cherry(left, u, v) || has_cherry(right, u, v),
        },
    }
}

#[test]
fn mandatory_releases_refute_global_optional_prefixes() {
    // a-b-m-r-s, with one optional leaf at b and another at m. Both
    // optima put only the *later*-ranked leaf below the m-r junction.
    let edges = [[0, 1], [1, 2], [2, 3], [3, 4], [1, 5], [2, 6]];
    for (bases, factors, expected) in [
        (
            ["1", "10000", "10000", "10000", "1", "1", "1"],
            ["1/10000", "1/100", "1/100", "1/10000", "1/2", "1/4"],
            "425/8",
        ),
        (
            ["1", "1000", "10000", "1000", "1", "1", "1"],
            ["1/1000", "1/1000", "1/100", "1/1000", "1/2", "1/4"],
            "121/16",
        ),
    ] {
        let case = json!({"name": "delayed-release", "n": 7, "m": 6, "edges": edges,
            "base_cards": bases, "edge_selectivities": factors});
        for algorithm in ["dpccp", "bushy-ikkbz"] {
            assert_eq!(solve(&case, algorithm, false)["value"], expected);
        }
        let mut inactive_floor = case.clone();
        inactive_floor["card_floor"] = json!("1/1000000000");
        for (input, flags) in [(&case, "g"), (&case, "cg"), (&inactive_floor, "g")] {
            let g = parse_bushy_features(flags).unwrap();
            let once = solve_using(
                input,
                "bushy-ikkbz",
                true,
                SupportBnbConfig {
                    max_probes: Some(1),
                    ..g
                },
            );
            assert_eq!(once["value"], expected);
            assert_eq!(once["stats"]["h2_one_shot_solves"], 1);
            assert_eq!(once["stats"]["kernel_probes"], 0);
        }
    }
}

// Reference min-plus DP stratified by the number of literal leaf-leaf joins.
// Unlike unrestricted dpccp this tests h=2 even when source OPT has h=1 or h>=3.
fn cherry_class_oracle(
    case: &PreparedCase<FactorizedOracle>,
) -> (num_bigint::BigUint, Option<num_bigint::BigUint>) {
    use num_bigint::BigUint;
    assert!(
        case.graph.n <= 12,
        "dense reference oracle is only for small fixtures"
    );
    let full = usize::try_from(case.graph.full).unwrap();
    let mut table = vec![[None, None, None]; full + 1];
    let mut cap = BigUint::from(1u8);
    for s in 1..=full {
        if s.is_power_of_two() {
            table[s][0] = Some(BigUint::ZERO);
            continue;
        }
        if !case.graph.connected(s as Mask) {
            continue;
        }
        let charge = case.card(s as Mask).unwrap();
        cap += &charge;
        let mut a = (s - 1) & s;
        while a != 0 {
            let b = s ^ a;
            if a < b {
                for i in 0..=2 {
                    for j in 0..=2 - i {
                        let h = i + j + usize::from(a.is_power_of_two() && b.is_power_of_two());
                        if h > 2 {
                            continue;
                        }
                        if let (Some(x), Some(y)) = (&table[a][i], &table[b][j]) {
                            let cost = x + y + &charge;
                            if table[s][h].as_ref().is_none_or(|old| &cost < old) {
                                table[s][h] = Some(cost);
                            }
                        }
                    }
                }
            }
            a = (a - 1) & s;
        }
    }
    (cap, table[full][2].take())
}

#[test]
fn exhaustive_two_cherry_search_matches_cherry_count_dp() {
    use super::hcherry::{solve_two_cherries, SeedLimits};
    let mut state = 0x7ca3_c853_d2e6_9d15u64;
    let mut next = |limit: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as usize % limit
    };
    let weights = ["1/1000", "1/31", "1/2", "1", "11/10", "3", "1000"];
    for trial in 0..540 {
        let n = 6 + next(4);
        let edges: Vec<_> = (1..n).map(|v| [v, next(v)]).collect();
        let bases: Vec<_> = (0..n)
            .map(|_| weights[next(weights.len())].to_string())
            .collect();
        let factors = (1..n)
            .map(|_| {
                {
                    if trial % 7 == 0 && next(5) == 0 {
                        "0"
                    } else {
                        weights[next(weights.len())]
                    }
                }
                .to_string()
            })
            .collect();
        let input = InputCase {
            name: format!("h2-oracle-{trial}"),
            n,
            m: n - 1,
            edges,
            base_cards: Some(bases),
            edge_selectivities: Some(factors),
            ..Default::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!()
        };
        let (cap, expected) = cherry_class_oracle(&case);
        let result = solve_two_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            case.graph.full,
            &cap,
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: usize::MAX,
            },
            |s| case.card(s),
            || false,
        )
        .unwrap();
        assert!(result.complete, "trial {trial}");
        if let Some((cost, plan)) = &result.best {
            assert_eq!(validate_plan(&case, plan).unwrap().scaled_cost, *cost);
        }
        assert_eq!(result.best.map(|(cost, _)| cost), expected, "trial {trial}");
    }
}

#[test]
fn cli_shape_bound_can_certify_without_a_probe() {
    let request = json!({"cases": [{
        "name": "weighted-path", "n": 4, "m": 3, "edges": [[0, 1], [1, 2], [2, 3]],
        "base_cards": ["2", "3", "5", "7"], "edge_selectivities": ["1", "1", "1"],
    }]});
    let request = serde_json::to_vec(&request).unwrap();
    let args = [
        "--input", "-", "--algorithm", "bushy-ikkbz", "--bnb-features", "none",
        "--max-probes", "0", "--instrument",
    ];
    let baseline = parse_options(args.map(str::to_owned).into_iter()).unwrap();
    let enabled = parse_options(args.into_iter().chain(["--shape-bound"]).map(str::to_owned))
        .unwrap();
    assert!(!enabled.bushy_config.edge_bijection_cherry_lb);
    assert_eq!(enabled.bushy_config.max_probes, Some(0));
    let baseline = &run_request(&request, &baseline, 0).unwrap()["results"][0];
    let enabled = &run_request(&request, &enabled, 0).unwrap()["results"][0];
    assert_eq!(baseline["status"], "probe-limit");
    assert_eq!(baseline["stats"]["shape_bound_used"], false);
    assert!(baseline["stats"]["shape_bound_root_proper"].is_null());
    assert_eq!(enabled["status"], "optimal");
    assert_eq!(enabled["plan_valid"], true);
    assert_eq!(enabled["value"], "246");
    assert_eq!(enabled["stats"]["probes"], 0);
    assert_eq!(enabled["stats"]["shape_bound_used"], true);
    // In a 2+2 split the pairs cost 6+35, not 6+6: they must face the same cut.
    assert_eq!(enabled["stats"]["shape_bound_root_proper"], "36");
}

#[test]
fn whole_tree_shape_bound_matches_dpccp_and_is_admissible_on_every_subtree() {
    let options = parse_options(
        ["--input", "-", "--algorithm", "bushy-ikkbz", "--shape-bound", "--instrument"]
            .into_iter()
            .map(str::to_owned),
    )
    .unwrap();
    let weights = ["0", "1e-80", "1/1000", "2/3", "1", "7/5", "1000", "1e80"];
    let mut state = 0xc24c_35e9_3d07_9261u64;
    let mut choose = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        ((state >> 32) as usize) % n
    };
    for trial in 0..64 {
        let n = 4 + trial % 5;
        // Keep a length-three path so the star shortcut cannot skip the chart.
        let mut edges = vec![[0, 1], [1, 2], [2, 3]];
        edges.extend((4..n).map(|v| [choose(v), v]));
        let bases: Vec<_> = (0..n).map(|_| weights[choose(weights.len())]).collect();
        let factors: Vec<_> = (1..n).map(|_| weights[choose(weights.len())]).collect();
        for floor in [None, Some("7/3"), Some("1e60")] {
            let input = json!({
                "name": format!("shape-{trial}-{floor:?}"),
                "n": n, "m": edges.len(), "edges": edges,
                "base_cards": bases, "edge_selectivities": factors, "card_floor": floor,
            });
            let request = json!({"cases": [input]});
            let request = serde_json::to_vec(&request).unwrap();
            let result = &run_request(&request, &options, 0).unwrap()["results"][0];
            let reference = solve(&input, "dpccp", false);
            assert_eq!(result["status"], "optimal", "{result}");
            assert_eq!(result["plan_valid"], true);
            assert_eq!(result["stats"]["shape_bound_used"], true);
            assert_eq!(result["value"], reference["value"], "{input}");

            let encoded = serde_json::to_vec(&input).unwrap();
            let PreparedInput::Factorized(case) =
                PreparedInput::prepare(serde_json::from_slice(&encoded).unwrap()).unwrap()
            else {
                panic!("expected a factorized tree");
            };
            assert_chart_admissible(&case, &edges);
        }
    }
}

fn assert_chart_admissible(case: &PreparedCase<FactorizedOracle>, edges: &[[usize; 2]]) {
    // Independent exact recurrence enumerates all split choices
    // via complementary connected masks, with no min-card or size relaxation.
    let proper = strong_bounds::proper_scaled(case.factorized_tree().unwrap(), &case.scale);
    assert!(
        case.graph.n <= 12,
        "dense reference oracle is only for small fixtures"
    );
    let mut exact = vec![None; 1 << case.graph.n];
    for mask in 1..=case.graph.full {
        let size = mask.count_ones() as usize;
        if size == 1 {
            exact[mask as usize] = Some(num_bigint::BigUint::ZERO);
        } else if is_connected(mask, edges) {
            let mut left = (mask - 1) & mask;
            let mut children = None;
            while left != 0 {
                let right = mask ^ left;
                if left < right {
                    if let (Some(a), Some(b)) = (&exact[left as usize], &exact[right as usize]) {
                        let cost = a + b;
                        if children.as_ref().is_none_or(|best| &cost < best) {
                            children = Some(cost);
                        }
                    }
                }
                left = (left - 1) & mask;
            }
            let children = children.unwrap();
            assert!(proper[size] <= children, "{} support {mask:#b}", case.name);
            exact[mask as usize] = Some(case.card(mask).unwrap() + children);
        }
    }
}

#[test]
fn no_two_cherry_certificate_for_active_floor_or_cycle() {
    for (cycle, floor) in [(true, None), (false, Some("1000000"))] {
        let mut edges = vec![[0, 1], [1, 2], [1, 3], [2, 4], [3, 5], [4, 6]];
        if cycle {
            edges.push([1, 4]);
        }
        let case = json!({"name":"guard", "n":7, "m": edges.len(), "edges":edges,
            "base_cards":["1", "3", "7", "2", "1/3", "11", "1"],
            "edge_selectivities":vec!["1/2"; edges.len()], "card_floor":floor});
        let expected = solve(&case, "dpccp", false);
        let g = parse_bushy_features("abcdfg").unwrap();
        let actual = solve_using(&case, "bushy-ikkbz", true, g);
        assert_eq!(actual["value"], expected["value"]);
        assert_eq!(actual["stats"]["h2_searches"], 0);
    }
}

#[test]
fn strict_pair_floor_on_an_induced_support_with_bit_63() {
    use super::hcherry::{solve_two_cherries, SeedLimits};
    let mut edges: Vec<_> = (0..57).map(|i| [i, i + 1]).collect();
    edges.extend([[57, 58], [58, 59], [59, 60], [60, 61], [58, 62], [59, 63]]);
    let mut bases = vec!["1".to_owned(); 64];
    for (v, base) in [(58, "1000"), (59, "10000"), (60, "1000")] {
        bases[v] = base.into();
    }
    let mut factors = vec!["1".to_owned(); 57];
    factors.extend(["1/1000", "1/1000", "1/100", "1/1000", "1/2", "1/4"].map(str::to_owned));
    let input = InputCase {
        name: "high-bit-subproblem".into(),
        n: 64,
        m: 63,
        edges,
        base_cards: Some(bases),
        edge_selectivities: Some(factors),
        ..Default::default()
    };
    let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
        unreachable!()
    };
    let optimum = &case.scale * 121u8 / 16u8;
    for strict_increment in [0u8, 1] {
        let cap = &optimum + strict_increment;
        let res = solve_two_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            full_mask(case.graph.n) ^ full_mask(57),
            &cap,
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: usize::MAX,
            },
            |s| case.card(s),
            || false,
        )
        .unwrap();
        assert!(res.complete);
        assert_eq!(
            res.best.as_ref().map(|(cost, _)| cost),
            (strict_increment == 1).then_some(&optimum)
        );
    }
}

#[test]
fn shape_bound_floors_only_complete_child_products() {
    use num_bigint::BigUint;

    let bases = ["1/32", "1", "1", "1"].map(str::to_owned);
    let factors = ["1", "16", "10"].map(str::to_owned);
    let edges = [[0, 1], [1, 2], [2, 3]];
    let (oracle, scale) = FactorizedOracle::new(&bases, &edges, &factors, Some("1")).unwrap();
    let chart = strong_bounds::proper_scaled(oracle.factorized_tree().unwrap(), &scale);
    // The proper joins on {0,1,2} and {0,1} each cost 1. In the first
    // child profile, clamping the 1/32 tail before multiplying by 16 is unsound.
    assert_eq!(chart[4], BigUint::from(2u8) * scale);
}

#[test]
fn shape_bound_rounds_in_scaled_units_and_sums_above_u64() {
    use num_bigint::BigUint;

    let chart = |n, base: &str, floor| {
        let edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let (oracle, scale) = FactorizedOracle::new(
            &vec![base.to_owned(); n],
            &edges,
            &vec!["1".to_owned(); n - 1],
            floor,
        )
        .unwrap();
        strong_bounds::proper_scaled(oracle.factorized_tree().unwrap(), &scale)
    };
    // Scale is 3. Two down-rounded thirds sum to just under 2 scaled units.
    assert_eq!(
        &*chart(4, "0", Some("1/3")),
        &[0u8, 0, 0, 0, 1].map(BigUint::from)
    );
    // All non-singletons saturate their mantissas, but the costs are summed in u128.
    assert_eq!(
        chart(64, "1e80", None)[64],
        BigUint::from((62 * u128::from(u64::MAX)) >> 32)
    );
}

#[test]
fn regional_shape_chart_excludes_outside_cuts_and_scales_dyadic_cost_exactly() {
    use super::strong_bounds::ShapeCharts;
    use num_bigint::BigUint;

    let input = json!({
        "name": "regional-interior-path", "n": 7, "m": 6,
        "edges": [[0, 3], [3, 1], [1, 4], [4, 2], [2, 5], [5, 6]],
        "base_cards": vec!["1"; 7],
        "edge_selectivities": ["1e-80", "0", "0.5", "0.5", "0.5", "1e80"],
        "card_floor": "0.3",
    });
    let encoded = serde_json::to_vec(&input).unwrap();
    let PreparedInput::Factorized(case) =
        PreparedInput::prepare(serde_json::from_slice(&encoded).unwrap()).unwrap()
    else {
        panic!("expected a factorized tree");
    };
    let region: Mask = ((1 as Mask) << 1) | ((1 as Mask) << 4) | ((1 as Mask) << 2) | ((1 as Mask) << 5);
    let mut charts = ShapeCharts::new(case.factorized_tree().unwrap());
    let full = charts.proper_scaled_in(case.graph.full, &case.scale);
    let induced = charts.proper_scaled_in(region, &case.scale);
    assert!(case.scale > BigUint::from(u128::MAX));
    assert!(full[3] < induced[3]);
    assert_eq!(&induced[3] * 2u8, case.scale);
}

#[test]
fn local_shape_bound_refines_a_proper_region_after_search_warmup() {
    let input = json!({
        "name": "regional-search-caterpillar", "n": 18, "m": 17,
        "edges": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8],
                  [8, 9], [9, 10], [10, 11], [1, 12], [3, 13], [5, 14], [7, 15],
                  [9, 16], [10, 17]],
        "base_cards": vec!["1"; 18],
        "edge_selectivities": ["2", "1/2", "3", "1", "3/2", "2/5", "2", "7/4", "1/3",
                               "5", "3/4", "3/2", "1/5", "5/2", "1/2", "4", "5/4"],
    });
    let reference = solve(&input, "dpccp", false);
    for features in ["none", "g"] {
        let result = solve_using(
            &input,
            "bushy-ikkbz",
            true,
            crate::bnb_config::SupportBnbConfig {
                local_shape_bound: true,
                ..parse_bushy_features(features).unwrap()
            },
        );
        assert_eq!(result["value"], reference["value"], "features={features}");
        let charts = result["stats"]["local_shape_charts"].as_u64().unwrap();
        assert!(charts >= 2, "features={features}, expected a proper region: {result}");
        if features == "g" {
            let stats = &result["stats"];
            let excluded = stats["pair_shape_exclusions"].as_u64().unwrap()
                + stats["triple_shape_exclusions"].as_u64().unwrap();
            assert!(excluded > 0, "expected a class-specific exclusion: {stats}");
        }
    }
}

#[test]
fn local_shape_bound_matches_dpccp_on_random_and_floored_trees() {
    let weights = ["0", "1e-80", "1/1000", "2/3", "1", "7/5", "1000", "1e80"];
    let mut state = 0xc24c_35e9_3d07_9261u64;
    let mut choose = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        ((state >> 32) as usize) % n
    };
    let configs = [
        ("default", crate::bnb_config::BUSHY_IKKBZ),
        ("none", parse_bushy_features("none").unwrap()),
    ];
    for trial in 0..32 {
        let n = 4 + trial % 5;
        let mut edges = vec![[0, 1], [1, 2], [2, 3]];
        edges.extend((4..n).map(|v| [choose(v), v]));
        let bases: Vec<_> = (0..n).map(|_| weights[choose(weights.len())]).collect();
        let factors: Vec<_> = (1..n).map(|_| weights[choose(weights.len())]).collect();
        for floor in [None, Some("7/3"), Some("1e60")] {
            let input = json!({
                "name": format!("local-shape-{trial}-{floor:?}"),
                "n": n, "m": edges.len(), "edges": edges,
                "base_cards": bases, "edge_selectivities": factors, "card_floor": floor,
            });
            let reference = solve(&input, "dpccp", false);
            for (features, config) in configs {
                let result = solve_using(
                    &input,
                    "bushy-ikkbz",
                    true,
                    crate::bnb_config::SupportBnbConfig {
                        local_shape_bound: true,
                        ..config
                    },
                );
                assert_eq!(result["value"], reference["value"], "features={features}: {input}");
            }
        }
    }
}

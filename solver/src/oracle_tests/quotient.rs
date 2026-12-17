//! Differential tests on physical supports, independent of quotient and wing transitions.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use num_bigint::BigUint;

use super::cardinality::FactorizedOracle;
use super::colored_chart::{self, ChartLimits};
use super::dpccp::run_dpccp;
use super::hcherry::{self, SeedLimits};
use super::leaf_quotient::{self, ExactQuotient, Limits};
use super::model::{
    exact_result_fields, validate_plan, Graph, InputCase, JoinTree, Mask, PreparedCase,
    PreparedInput, SearchDeadline,
};
use super::quotient_replay;

type Case = PreparedCase<FactorizedOracle>;
type SeedCosts = BTreeMap<Vec<Mask>, BigUint>;

#[test]
fn colored_bounds_cover_all_cherry_strata_of_small_labeled_trees() {
    let weights = ["0", "1/31", "2/3", "1", "11/7", "19"];
    for n in 2..=5 {
        let pairs: Vec<_> = (0..n)
            .flat_map(|u| (u + 1..n).map(move |v| [u, v]))
            .collect();
        for edge_set in 0..1usize << pairs.len() {
            if edge_set.count_ones() as usize != n - 1 {
                continue;
            }
            let edges: Vec<_> = pairs
                .iter()
                .copied()
                .enumerate()
                .filter_map(|(i, e)| (edge_set & (1 << i) != 0).then_some(e))
                .collect();
            if Graph::new(n, &edges, n - 1).is_err() {
                continue;
            }
            let bases = (0..n)
                .map(|i| weights[(edge_set + i) % weights.len()])
                .collect();
            let factors = (0..n - 1)
                .map(|i| weights[(edge_set + 3 * i + 1) % weights.len()])
                .collect();
            let floor = (edge_set % 3 == 0).then_some("7/5");
            let case = fixture(
                format!("labeled-tree-{n}-{edge_set}"),
                edges,
                bases,
                factors,
                floor,
            );
            let (exact, _) = physical_strata(&case, case.graph.full);
            assert_dpccp(&case, exact.values().min().unwrap());
            assert_colored_bounds(&case, case.graph.full, edge_set % n, &exact);
        }
    }
}

#[test]
fn randomized_inventory_bounds_and_exact_quotient_match_physical_supports() {
    let mut random = Random(0x9fac_42cd_7da7_3d18);
    let weights = ["0", "1e-80", "1/17", "3/5", "1", "11/7", "1e80"];
    for trial in 0..224 {
        let n = 5 + trial % 5;
        let edges = random.tree(n);
        let mut bases: Vec<_> = (0..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let mut factors: Vec<_> = (1..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let graph = Graph::new(n, &edges, n - 1).unwrap();
        let leaves: Vec<_> = (0..n)
            .filter(|&v| graph.adjacency[v].is_power_of_two())
            .collect();
        for (&leaf, (base, factor)) in leaves.iter().zip([("2", "1/2"), ("1/3", "3")]) {
            bases[leaf] = base;
            factors[edges.iter().position(|e| e.contains(&leaf)).unwrap()] = factor;
        }
        let floor = [None, Some("7/5"), Some("1e50")][trial % 3];
        let case = fixture(format!("inventory-{trial}"), edges, bases, factors, floor);
        let support = case.graph.full;
        let (exact, cap) = physical_strata(&case, support);
        let optimum = exact.values().min().unwrap();
        assert_dpccp(&case, optimum);
        assert_colored_bounds(&case, support, random.index(n), &exact);
        assert_quotient(&case, optimum);
        let incumbent = if trial % 2 == 0 { cap } else { optimum + 1u8 };
        assert_inventory_bounds(&case, &exact, 0, &incumbent);
        assert_inventory_bounds(&case, &exact, bit(leaves[0]), &incumbent);
    }
}

#[test]
fn heterogeneous_inventory_keeps_physical_cherries_in_the_four_plus_bin() {
    let case = fixture(
        "four-plus-path".to_owned(),
        path(0..10),
        vec!["2", "7", "3", "2", "3", "5", "7", "2", "3", "1"],
        vec![
            "1/4", "1/7", "2/7", "1/3", "1/2", "2/3", "2/5", "1/7", "5/4",
        ],
        Some("7/5"),
    );
    let (exact, cap) = physical_strata(&case, case.graph.full);
    let five_seeds: Vec<_> = (0..10).step_by(2).map(|v| bit(v) | bit(v + 1)).collect();
    assert!(exact.contains_key(&five_seeds));
    assert_colored_bounds(&case, case.graph.full, 4, &exact);
    assert_inventory_bounds(&case, &exact, 0, &cap);
    assert_inventory_bounds(&case, &exact, bit(0), &cap);

    let root_cost = case.card(case.graph.full).unwrap();
    let closed = leaf_quotient::seed_bounds(
        &case,
        case.graph.full,
        0,
        &root_cost,
        &deadline(),
        Limits::default(),
    )
    .unwrap()
    .expect("root charge alone closes the strict incumbent");
    assert!(closed.seeds.is_empty());
}

#[test]
fn fixed_and_unrestricted_wings_match_each_seed_stratum() {
    let mut random = Random(0x9898_707a_8568_3471);
    let weights = ["1/53", "1/7", "5/7", "1", "13/11", "19", "127"];
    let mut triples = 0;
    for trial in 0..224 {
        let n = 6 + trial % 4;
        let edges = if trial % 3 == 0 {
            path(0..n)
        } else {
            random.tree(n)
        };
        let bases = (0..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let factors = (1..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let case = fixture(format!("seed-wings-{trial}"), edges, bases, factors, None);
        let (exact, cap) = physical_strata(&case, case.graph.full);
        assert_dpccp(&case, exact.values().min().unwrap());
        let tree = case.factorized_tree().unwrap();
        for (seeds, cost) in exact.iter().filter(|(seeds, _)| seeds.len() <= 3) {
            triples += usize::from(seeds.len() == 3);
            assert_fixed_cherries(&case, case.graph.full, seeds, &cap, cost);
            if seeds.len() == 3 {
                let tied = hcherry::solve_fixed_cherries(
                    &case.graph,
                    tree,
                    case.graph.full,
                    seeds,
                    cost,
                    wing_limits(),
                    |s| case.card(s),
                    || false,
                )
                .unwrap();
                assert!(
                    tied.complete && tied.best.is_none(),
                    "{} {seeds:?}: equality is not improvement",
                    case.name
                );
            }
        }
        for (count, result) in [
            (
                1,
                hcherry::solve_one_cherry(
                    &case.graph,
                    tree,
                    case.graph.full,
                    &cap,
                    wing_limits(),
                    |s| case.card(s),
                    || false,
                ),
            ),
            (
                2,
                hcherry::solve_two_cherries(
                    &case.graph,
                    tree,
                    case.graph.full,
                    &cap,
                    wing_limits(),
                    |s| case.card(s),
                    || false,
                ),
            ),
        ] {
            let result = result.unwrap();
            let optimum = exact
                .iter()
                .filter_map(|(seeds, cost)| (seeds.len() == count).then_some(cost))
                .min();
            assert!(result.complete, "{} H={count}: incomplete", case.name);
            assert_eq!(
                result.best.as_ref().map(|(cost, _)| cost),
                optimum,
                "{} H={count}",
                case.name
            );
            if let Some((cost, plan)) = result.best {
                assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
                assert_eq!(plan_cherries(&plan).len(), count);
            }
        }
    }
    assert!(
        triples >= 224,
        "fixed H=3 coverage must be nonvacuous: {triples}"
    );
}

#[test]
fn physical_replay_matches_strict_caps_and_exact_seed_families() {
    for (name, factor, floor) in [
        ("positive", "5/7", None),
        ("zero", "0", None),
        ("floored", "5/7", Some("1000")),
        ("zero-and-floor", "0", Some("7/5")),
    ] {
        let case = fixture(
            format!("physical-replay-{name}"),
            path(0..8),
            vec!["2", "7", "3", "2", "3", "5", "7", "2"],
            vec!["1/4", "1/7", "2/7", factor, "1/2", "2/3", "2/5"],
            floor,
        );
        let support = case.graph.full;
        let (exact, any_plan_cap) = physical_strata(&case, support);
        let optimum = exact.values().min().unwrap();
        assert_dpccp(&case, optimum);
        let mut caps = vec![optimum.clone(), optimum + 1u8];
        if *optimum != BigUint::ZERO {
            caps.push(optimum - 1u8);
        }
        for cap in caps {
            let result = quotient_replay::replay(&case, support, &cap, &deadline()).unwrap();
            assert!(result.complete, "{name}: replay under cap {cap}");
            assert_eq!(
                result.best.as_ref().map(|(cost, _)| cost),
                (optimum < &cap).then_some(optimum)
            );
            if let Some((cost, plan)) = result.best {
                assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
            }
        }

        let h4: Vec<_> = exact
            .keys()
            .filter(|seeds| seeds.len() == 4)
            .cloned()
            .collect();
        assert!(!h4.is_empty());
        let mut union = h4.clone();
        union.push(exact.keys().find(|seeds| seeds.len() == 2).unwrap().clone());
        let needs_exact_cuts = factor == "0" || floor.is_some();
        for (family, one_seed) in [
            (vec![vec![bit(3) | bit(4)]], true),
            (h4, false),
            (union, false),
        ] {
            let restricted_optimum = family.iter().map(|seeds| &exact[seeds]).min().unwrap();
            let result = quotient_replay::replay_with(
                &case,
                support,
                &any_plan_cap,
                &deadline(),
                |_| 0,
                Some(&family),
            )
            .unwrap();
            assert!(result.complete, "{name}: restricted replay");
            assert_eq!(result.stats.inventories, family.len());
            if one_seed {
                assert_eq!(
                    result.stats.seeded_schedules > 0,
                    !needs_exact_cuts,
                    "{name}: one-seed shortcut guard"
                );
            }
            let (cost, plan) = result.best.unwrap();
            assert_eq!(&cost, restricted_optimum);
            assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
            assert!(family.contains(&plan_cherries(&plan)));
        }

        if needs_exact_cuts {
            let linear = hcherry::solve_one_cherry(
                &case.graph,
                case.factorized_tree().unwrap(),
                support,
                &any_plan_cap,
                wing_limits(),
                |s| case.card(s),
                || false,
            )
            .unwrap();
            assert!(
                !linear.complete && linear.best.is_none(),
                "{name}: H1 lacks its factorization guard"
            );
        }
    }
}

#[test]
fn fixed_inventory_outside_filters_physical_replay_at_the_strict_cap() {
    let case = fixture(
        "outside-pendant-seed".to_owned(),
        path(0..7),
        vec!["1", "1", "1", "1", "1", "1", "7"],
        vec!["1"; 6],
        None,
    );
    let support = case.graph.full;
    let pendant = bit(0);
    let seeds = vec![pendant | bit(1), bit(3) | bit(4)];
    assert!(case.graph.adjacency[0].is_power_of_two());
    let (strata, _) = physical_strata(&case, support);
    let optimum = &strata[&seeds];
    let family = [seeds];
    let remainder = support ^ bit(6);
    // A legal operand of this matching, but using it places the heavy leaf below the root.
    let expensive_operand = bit(3) | bit(4) | bit(5) | bit(6);
    assert_eq!(optimum, &(&case.scale * 12u8));

    for strict_room in [true, false] {
        let cap = optimum + u8::from(strict_room);
        let deadline = deadline();
        let result = leaf_quotient::with_fixed_inventory(
            &case,
            support,
            0,
            &family[0],
            &cap,
            &deadline,
            Limits::default(),
            |table| {
                assert_eq!(&table.root_lower, optimum);
                assert_eq!(table.eligible(remainder), strict_room);
                assert!(!table.eligible(expensive_operand));
                let mut queried_remainder = false;
                let result = quotient_replay::replay_filtered(
                    &case,
                    support,
                    &cap,
                    &deadline,
                    |s| table.proper_at(s, quotient_replay::FRACTION_BITS),
                    Some(&family),
                    |s| {
                        queried_remainder |= s == remainder;
                        table.eligible(s)
                    },
                )?;
                if strict_room {
                    assert!(
                        queried_remainder,
                        "physical replay must consult the outside chart"
                    );
                }
                Ok(result)
            },
        )
        .unwrap()
        .expect("compact inventory should admit a complete outside chart");
        assert!(result.complete);
        assert_eq!(
            result.best.as_ref().map(|(cost, _)| cost),
            strict_room.then_some(optimum)
        );
        if let Some((cost, plan)) = result.best {
            assert_eq!(plan_cherries(&plan), family[0]);
            assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
        }
    }
}

#[test]
fn randomized_fixed_chart_lowest_junction_replay_matches_physical_h3() {
    let mut random = Random(0x754a_86d3_cb19_401e);
    let weights = ["1/53", "1/7", "5/7", "1", "13/11", "19", "127"];
    let trunk_seeds: Vec<_> = (0..6).step_by(2).map(|v| bit(v) | bit(v + 1)).collect();
    let mut projected = 0;
    for trial in 0..24 {
        let n = 7 + trial % 4;
        let mut edges = path(0..6);
        edges.extend((6..n).map(|v| [v, random.index(v)]));
        let bases = (0..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let factors = (1..n)
            .map(|_| weights[random.index(weights.len())])
            .collect();
        let case = fixture(format!("lowest-h3-{trial}"), edges, bases, factors, None);
        let support = case.graph.full;
        let (strata, any_plan_cap) = physical_strata(&case, support);
        let triples: Vec<_> = strata.keys().filter(|seeds| seeds.len() == 3).collect();
        let seeds = if trial % 2 == 0 {
            &trunk_seeds
        } else {
            triples[random.index(triples.len())]
        };
        let optimum = &strata[seeds];
        let endpoints = seeds.iter().copied().fold(0, |a, b| a | b);
        let optional =
            (0..n).find(|&v| endpoints & bit(v) == 0 && case.graph.adjacency[v].is_power_of_two());
        projected += usize::from(optional.is_some());
        // One optional pendant exercises the quotient while guaranteeing unique physical lifts.
        let pinned = support ^ optional.map_or(0, bit);
        let strict_cap = optimum + 1u8;
        for (cap, improves) in [(&any_plan_cap, true), (&strict_cap, true), (optimum, false)] {
            let deadline = deadline();
            let result = leaf_quotient::with_fixed_inventory(
                &case,
                support,
                pinned,
                seeds,
                cap,
                &deadline,
                Limits::default(),
                |table| {
                    let operands = table
                        .lowest_operands()
                        .expect("every arc has a uniquely liftable operand");
                    if improves {
                        assert!(
                            !operands.is_empty(),
                            "{} {seeds:?}: missing lowest operands",
                            case.name
                        );
                    }
                    hcherry::solve_lowest_operands(
                        &case.graph,
                        case.factorized_tree().unwrap(),
                        support,
                        seeds,
                        operands,
                        cap,
                        wing_limits(),
                        |s| case.card(s),
                        || false,
                    )
                },
            )
            .unwrap()
            .expect("small fixed-matching chart must finish");
            assert!(
                result.complete,
                "{} {seeds:?} at {cap}: incomplete",
                case.name
            );
            assert_eq!(
                result.best.as_ref().map(|(cost, _)| cost),
                improves.then_some(optimum),
                "{} {seeds:?} at {cap}",
                case.name
            );
            if let Some((cost, plan)) = result.best {
                assert_eq!(&plan_cherries(&plan), seeds);
                assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
            }
        }
    }
    assert!(
        projected > 0,
        "at least one completed chart must collapse a pendant"
    );
}

#[test]
fn wide_path_preserves_cross_word_colors_and_matches_dpccp() {
    let n = Mask::BITS.min(65) as usize;
    let labels: Vec<_> = [n - 1, n - 2].into_iter().chain(0..n - 2).collect();
    let mut bases = vec!["1"; n];
    bases[labels[0]] = "3";
    bases[labels[n - 1]] = "1/5";
    let mut factors = vec!["1"; n - 1];
    factors[0] = "1/3";
    factors[n - 2] = "5";
    let case = fixture(
        "wide-path".to_owned(),
        path(labels.iter().copied()),
        bases,
        factors,
        None,
    );
    let optimum = &case.scale * BigUint::from(n - 1);
    assert_dpccp(&case, &optimum);
    assert_quotient(&case, &optimum);
    let result =
        quotient_replay::replay(&case, case.graph.full, &(&optimum + 1u8), &deadline()).unwrap();
    assert!(result.complete);
    let (cost, plan) = result
        .best
        .expect("wide replay must find the strict improvement");
    assert_eq!(cost, optimum);
    assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, optimum);

    let support = labels[..9].iter().map(|&v| bit(v)).fold(0, |a, b| a | b);
    let (exact, _) = physical_strata(&case, support);
    let bins = assert_colored_bounds(&case, support, labels[1], &exact);
    assert_eq!(bins, std::array::from_fn(|_| Some(&case.scale * 8u8)));
}

#[test]
fn wide_double_star_quotients_equal_products_across_distinct_anchors() {
    let n = Mask::BITS as usize;
    let high_anchor = n - 1;
    let heavy = n - 2;
    let mut edges = vec![[0, high_anchor]];
    let mut bases = vec!["1"; n];
    let mut factors = vec!["1"];
    for v in 1..heavy {
        let (anchor, base, factor) = if v % 2 == 0 {
            (0, "2", "1/2")
        } else {
            (high_anchor, "1/3", "3")
        };
        edges.push([anchor, v]);
        bases[v] = base;
        factors.push(factor);
    }
    edges.push([high_anchor, heavy]);
    bases[heavy] = "2";
    factors.push("1");
    let case = fixture(
        "wide-double-star".to_owned(),
        edges,
        bases,
        factors,
        Some("3/2"),
    );
    // The full output costs 2. Joining the heavy pendant last attains the floor at every other join.
    let optimum = &case.scale * BigUint::from(3 * (n - 2) + 4) / 2u8;
    let limits = Limits {
        max_rows: 10,
        max_labels: 1024,
        ..Limits::default()
    };
    let ExactQuotient::Optimum { cost, plan } =
        leaf_quotient::exact(&case, case.graph.full, &optimum, &deadline(), limits)
            .unwrap()
            .expect("a compact cross-anchor quotient needs at most ten core rows")
    else {
        panic!("the exact optimum ties the incumbent");
    };
    assert_eq!(cost, optimum);
    assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, optimum);
}

#[test]
fn fixed_three_wings_reconstruct_a_full_width_tree() {
    let n = Mask::BITS.min(65) as usize;
    let high = n - 1;
    let edges: Vec<_> = [[0, high], [high, high - 1], [0, 1], [1, 2], [0, 3], [3, 4]]
        .into_iter()
        .chain((5..high - 1).map(|v| [0, v]))
        .collect();
    let case = fixture(
        "wide-three-wings".to_owned(),
        edges,
        vec!["1"; n],
        vec!["1"; n - 1],
        None,
    );
    let seeds = [bit(1) | bit(2), bit(3) | bit(4), bit(high - 1) | bit(high)];
    let optimum = &case.scale * BigUint::from(n - 1);
    assert_fixed_cherries(&case, case.graph.full, &seeds, &(&optimum + 1u8), &optimum);
}

#[test]
fn forced_cut_peel_keeps_the_strict_residual_and_lifts_the_full_plan() {
    let case = fixture(
        "forced-expensive-endpoint".to_owned(),
        path(0..6),
        vec!["4", "1", "1", "1", "1", "1"],
        vec!["1"; 5],
        None,
    );
    let optimum = &case.scale * 8u8;
    assert_dpccp(&case, &optimum);
    let incumbent = &optimum + &case.scale;
    let screened = colored_chart::peel_forced_cuts(
        &case,
        case.graph.full,
        &incumbent,
        ChartLimits {
            max_work: 0,
            ..ChartLimits::default()
        },
        &deadline(),
    )
    .unwrap()
    .expect("exact cut screening remains available");
    assert!(screened.cuts.is_empty() && !screened.cannot_improve);
    let peeled = colored_chart::peel_forced_cuts(
        &case,
        case.graph.full,
        &incumbent,
        ChartLimits::default(),
        &deadline(),
    )
    .unwrap()
    .expect("forced endpoint peel should finish");
    assert!(!peeled.cannot_improve);
    assert_eq!(peeled.cuts.len(), 1);
    assert_eq!(peeled.support, case.graph.full ^ bit(0));
    assert_eq!(peeled.incumbent, &case.scale * 5u8);
    let residual = (2..6).fold(JoinTree::Leaf(1), |left, v| {
        JoinTree::Join(Box::new(left), Box::new(JoinTree::Leaf(v)))
    });
    let plan = peeled.reconstruct(residual);
    assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, optimum);
}

#[test]
fn exact_leaf_quotient_distinguishes_strict_exclusion_from_ineligibility() {
    let path_fixture = |last| {
        fixture(
            format!("endpoint-multiplier-{last}"),
            path(0..4),
            vec!["1", "10", "1", "1"],
            vec!["1", "1/2", last],
            None,
        )
    };
    let homogeneous = path_fixture("1");
    let (strata, _) = physical_strata(&homogeneous, homogeneous.graph.full);
    let optimum = strata.values().min().unwrap();
    assert_dpccp(&homogeneous, optimum);
    assert_quotient(&homogeneous, optimum);
    let below = optimum - 1u8;
    assert!(matches!(
        leaf_quotient::exact(
            &homogeneous,
            homogeneous.graph.full,
            &below,
            &deadline(),
            Limits::default()
        )
        .unwrap(),
        Some(ExactQuotient::NoImprovement)
    ));

    // The pendant multipliers have the same f64 representation, but are not equal as rationals.
    let heterogeneous = path_fixture("9007199254740993/9007199254740992");
    let (_, cap) = physical_strata(&heterogeneous, heterogeneous.graph.full);
    assert!(leaf_quotient::exact(
        &heterogeneous,
        heterogeneous.graph.full,
        &cap,
        &deadline(),
        Limits::default()
    )
    .unwrap()
    .is_none());
}

#[test]
fn exhausted_attempts_do_not_return_certificates() {
    let case = fixture(
        "exhaustion".to_owned(),
        path(0..8),
        vec!["1"; 8],
        vec!["1"; 7],
        None,
    );
    let support = case.graph.full;
    let cap = &case.scale * 57u8;
    let deadline = deadline();
    assert!(colored_chart::colored_bounds(
        &case,
        support,
        3,
        &[bit(0) | bit(7)],
        ChartLimits {
            max_work: 0,
            ..ChartLimits::default()
        },
        &deadline,
    )
    .unwrap()
    .is_none());
    let tiny = || Limits {
        max_work: 0,
        ..Limits::default()
    };
    assert!(
        leaf_quotient::exact(&case, support, &cap, &deadline, tiny())
            .unwrap()
            .is_none()
    );
    assert!(
        leaf_quotient::cherry_bounds(&case, support, 0, &cap, &deadline, tiny())
            .unwrap()
            .is_none()
    );
    assert!(
        leaf_quotient::seed_bounds(&case, support, 0, &cap, &deadline, tiny())
            .unwrap()
            .is_none()
    );
    let expired = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
    assert!(
        leaf_quotient::exact(&case, support, &cap, &expired, Limits::default())
            .unwrap()
            .is_none()
    );
    let seeds = [bit(0) | bit(1), bit(3) | bit(4), bit(6) | bit(7)];
    for (limits, cancelled) in [
        (
            SeedLimits {
                max_work: 0,
                max_candidates: usize::MAX,
            },
            false,
        ),
        (
            SeedLimits {
                max_work: usize::MAX,
                max_candidates: 0,
            },
            false,
        ),
        (wing_limits(), true),
    ] {
        let result = hcherry::solve_fixed_cherries(
            &case.graph,
            case.factorized_tree().unwrap(),
            support,
            &seeds,
            &cap,
            limits,
            |s| case.card(s),
            || cancelled,
        )
        .unwrap();
        assert!(!result.complete);
    }
}

fn assert_colored_bounds(
    case: &Case,
    support: Mask,
    root: usize,
    exact: &SeedCosts,
) -> [Option<BigUint>; 4] {
    let mask_for = |include: fn(usize) -> bool| {
        (0..case.graph.n)
            .filter(|&v| include(v))
            .fold(0, |mask, v| mask | bit(v))
            & support
    };
    let first = mask_for(|v| v % 2 == 0) | bit(root);
    let second = mask_for(|v| v % 3 != 1) | bit(root);
    let mut colors: Vec<_> = [first, second]
        .into_iter()
        .filter(|&c| c != support)
        .collect();
    colors.dedup();
    let bounds = colored_chart::colored_bounds(
        case,
        support,
        root,
        &colors,
        ChartLimits::default(),
        &deadline(),
    )
    .unwrap()
    .expect("bounded connected fixture should admit a chart");
    let root_cost = case.card(support).unwrap();
    for (i, bound) in bounds.iter().enumerate() {
        let actual = exact
            .iter()
            .filter_map(|(seeds, cost)| (seeds.len().min(4) == i + 1).then_some(cost))
            .min();
        if let Some(actual) = actual {
            let bound = bound
                .as_ref()
                .unwrap_or_else(|| panic!("{} missing H={}", case.name, i + 1));
            assert!(
                &root_cost <= bound && bound <= actual,
                "{} H={}: root {root_cost}, bound {bound}, optimum {actual}",
                case.name,
                i + 1
            );
        }
    }
    bounds
}

fn assert_inventory_bounds(case: &Case, exact: &SeedCosts, pinned: Mask, incumbent: &BigUint) {
    let support = case.graph.full;
    let deadline = deadline();
    let classes = leaf_quotient::cherry_bounds(
        case,
        support,
        pinned,
        incumbent,
        &deadline,
        Limits::default(),
    )
    .unwrap()
    .expect("bounded fixture should admit a cherry-count chart");
    let bushy = leaf_quotient::bushy_bounds(
        case,
        support,
        pinned,
        incumbent,
        &deadline,
        Limits::default(),
    )
    .unwrap()
    .expect("bounded fixture should admit a nonlinear chart");
    let census = leaf_quotient::seed_bounds(
        case,
        support,
        pinned,
        incumbent,
        &deadline,
        Limits::default(),
    )
    .unwrap()
    .expect("bounded fixture should admit a physical seed census");
    assert!(
        &census.root_lower <= exact.values().min().unwrap(),
        "{}: root lower",
        case.name
    );

    let nonlinear = exact
        .iter()
        .filter_map(|(seeds, cost)| (seeds.len() >= 2).then_some(cost))
        .min();
    assert!(&bushy.root_lower <= exact.values().min().unwrap().min(incumbent));
    if let Some(nonlinear) = nonlinear {
        assert!(
            &bushy.at_least_two <= nonlinear.min(incumbent),
            "{}: nonlinear bound",
            case.name
        );
    }
    let mut lower_by_seed = BTreeMap::new();
    for mut seed in census.seeds {
        seed.cherries.sort_unstable();
        assert!(lower_by_seed.insert(seed.cherries, seed.lower).is_none());
    }
    for (seeds, optimum) in exact {
        assert!(
            &classes.by_count[seeds.len().min(4)] <= optimum.min(incumbent),
            "{} {seeds:?}: count bound",
            case.name
        );
        if optimum < incumbent {
            let lower = lower_by_seed
                .get(seeds)
                .unwrap_or_else(|| panic!("{}: missing improving {seeds:?}", case.name));
            assert!(
                lower <= optimum,
                "{} {seeds:?}: seed bound {lower} > {optimum}",
                case.name
            );
        }
    }
}

fn assert_quotient(case: &Case, optimum: &BigUint) {
    let result = leaf_quotient::exact(
        case,
        case.graph.full,
        optimum,
        &deadline(),
        Limits::default(),
    )
    .unwrap();
    let Some(ExactQuotient::Optimum { cost, plan }) = result else {
        panic!(
            "{}: an exact homogeneous quotient must retain the optimum on an incumbent tie",
            case.name
        );
    };
    assert_eq!(&cost, optimum, "{}: quotient cost", case.name);
    assert_eq!(
        validate_plan(case, &plan).unwrap().scaled_cost,
        cost,
        "{}: quotient reconstruction",
        case.name
    );
}

fn assert_fixed_cherries(
    case: &Case,
    support: Mask,
    seeds: &[Mask],
    cap: &BigUint,
    optimum: &BigUint,
) {
    let result = hcherry::solve_fixed_cherries(
        &case.graph,
        case.factorized_tree().unwrap(),
        support,
        seeds,
        cap,
        wing_limits(),
        |s| case.card(s),
        || false,
    )
    .unwrap();
    assert!(result.complete, "{} {seeds:?}: incomplete", case.name);
    let (cost, plan) = result
        .best
        .unwrap_or_else(|| panic!("{}: missing {seeds:?}", case.name));
    assert_eq!(&cost, optimum, "{} {seeds:?}: fixed optimum", case.name);
    assert_eq!(validate_plan(case, &plan).unwrap().scaled_cost, cost);
    assert_eq!(
        plan_cherries(&plan).as_slice(),
        seeds,
        "{}: fixed original cherry identities",
        case.name
    );
}

fn assert_dpccp(case: &Case, optimum: &BigUint) {
    let result = run_dpccp(case, None, false, false, false).unwrap();
    assert_eq!(result["status"], "optimal", "{}", case.name);
    assert_eq!(result["plan_valid"], true, "{}", case.name);
    assert_eq!(
        result["value"],
        exact_result_fields(case, optimum).1,
        "{}: DPccp",
        case.name
    );
}

// Enumerate all (unordered) physical splits, stratifying by the original cherry-edge masks.
// This chart knows no rooted profiles, leaf counts, release menus, or synthetic vertices.
fn physical_strata(case: &Case, support: Mask) -> (SeedCosts, BigUint) {
    assert!(support.count_ones() <= 10);
    let mut masks = Vec::new();
    let mut mask = support;
    while mask != 0 {
        masks.push(mask);
        mask = (mask - 1) & support;
    }
    let mut table = BTreeMap::<Mask, SeedCosts>::new();
    let mut cap = BigUint::from(1u8);
    for s in masks.into_iter().rev() {
        if s.is_power_of_two() {
            table.insert(s, BTreeMap::from([(Vec::new(), BigUint::ZERO)]));
            continue;
        }
        if !case.graph.connected(s) {
            continue;
        }
        let charge = case.card(s).unwrap();
        cap += &charge;
        let mut row = SeedCosts::new();
        let mut a = (s - 1) & s;
        while a != 0 {
            let b = s ^ a;
            if a < b {
                if let (Some(left), Some(right)) = (table.get(&a), table.get(&b)) {
                    for (left_seeds, left_cost) in left {
                        for (right_seeds, right_cost) in right {
                            let mut seeds = left_seeds.clone();
                            seeds.extend(right_seeds.iter().copied());
                            if s.count_ones() == 2 {
                                seeds.push(s);
                            }
                            seeds.sort_unstable();
                            let cost = left_cost + right_cost + &charge;
                            row.entry(seeds)
                                .and_modify(|old| {
                                    if cost < *old {
                                        *old = cost.clone();
                                    }
                                })
                                .or_insert(cost);
                        }
                    }
                }
            }
            a = (a - 1) & s;
        }
        table.insert(s, row);
    }
    (table.remove(&support).unwrap(), cap)
}

fn plan_cherries(plan: &JoinTree) -> Vec<Mask> {
    fn visit(plan: &JoinTree, cherries: &mut Vec<Mask>) {
        if let JoinTree::Join(left, right) = plan {
            if let (JoinTree::Leaf(a), JoinTree::Leaf(b)) = (&**left, &**right) {
                cherries.push(bit(*a) | bit(*b));
            } else {
                visit(left, cherries);
                visit(right, cherries);
            }
        }
    }
    let mut seeds = Vec::new();
    visit(plan, &mut seeds);
    seeds.sort_unstable();
    seeds
}

fn fixture(
    name: String,
    edges: Vec<[usize; 2]>,
    bases: Vec<&str>,
    factors: Vec<&str>,
    floor: Option<&str>,
) -> Case {
    let input = InputCase {
        name,
        n: bases.len(),
        m: edges.len(),
        edges,
        base_cards: Some(bases.into_iter().map(str::to_owned).collect()),
        edge_selectivities: Some(factors.into_iter().map(str::to_owned).collect()),
        card_floor: floor.map(str::to_owned),
        ..InputCase::default()
    };
    let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
        panic!("expected a factorized fixture");
    };
    case
}

fn path(labels: impl IntoIterator<Item = usize>) -> Vec<[usize; 2]> {
    let labels: Vec<_> = labels.into_iter().collect();
    labels.windows(2).map(|p| [p[0], p[1]]).collect()
}

fn bit(v: usize) -> Mask {
    Mask::from(1u8) << v
}

fn deadline() -> SearchDeadline {
    SearchDeadline::new(Instant::now(), None)
}

fn wing_limits() -> SeedLimits {
    SeedLimits {
        max_work: 500_000,
        max_candidates: 50_000,
    }
}

struct Random(u64);

impl Random {
    fn index(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 32) as usize) % n
    }

    fn tree(&mut self, n: usize) -> Vec<[usize; 2]> {
        let mut labels: Vec<_> = (0..n).collect();
        for i in (1..n).rev() {
            labels.swap(i, self.index(i + 1));
        }
        (1..n).map(|v| [labels[v], labels[self.index(v)]]).collect()
    }
}

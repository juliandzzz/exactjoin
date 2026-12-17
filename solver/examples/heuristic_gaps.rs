//! Exact-cost audit of join-order seeds; reads native request envelopes as JSONL.

type Word = u128;

#[cfg(test)]
#[allow(unused_macros)]
macro_rules! wide_test {
    ($item:item) => {
        $item
    };
}

#[allow(dead_code)]
#[path = "../src/bushy_ikkbz.rs"]
mod bushy_ikkbz;
#[allow(dead_code)]
#[path = "../src/cardinality/mod.rs"]
mod cardinality;
#[allow(dead_code)]
#[path = "../src/cyclic_bounds.rs"]
mod cyclic_bounds;
#[allow(dead_code)]
#[path = "../src/input.rs"]
mod input;
#[allow(dead_code)]
#[path = "../src/model.rs"]
mod model;

use std::borrow::Borrow;
use std::collections::{hash_map::Entry, HashMap};
use std::io::{self, BufRead, Write};

use bushy_ikkbz::ikkbz_order_from_root_in;
use cardinality::{CardinalityOracle, FactorizedTreeData};
use model::{
    exact_result_fields, validate_plan, Graph, JoinTree, Mask, PreparedCase, PreparedInput,
};
use num_bigint::BigUint;
use serde_json::{json, Value};

type InputRoot<'a> = input::InputRoot<'a, Word>;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let root: InputRoot = serde_json::from_str(&line)?;
        for input in root.cases {
            let row = match PreparedInput::prepare(input)? {
                PreparedInput::Table(case) => audit(&case)?,
                PreparedInput::Factorized(case) => audit(&case)?,
            };
            serde_json::to_writer(&mut output, &row)?;
            writeln!(output)?;
        }
    }
    output.flush()?;
    Ok(())
}

fn audit<O: CardinalityOracle>(case: &PreparedCase<O>) -> Result<Value, String> {
    let g = &case.graph;
    let calibrated = case
        .factorized_tree()
        .filter(|tree| tree.floor_free_mask == g.full);
    let tree_reason = if case.factorized_tree().is_some() {
        "active_floor"
    } else {
        "no_factorized_tree"
    };
    let mut cards = Cards {
        case,
        cached: HashMap::new(),
    };
    let greedy = greedy(g, &mut cards)?;
    let root = if g.n > 1 {
        cards.get(g.full)?
    } else {
        BigUint::ZERO
    };
    let mut row = json!({
        "case": case.name,
        "n": g.n,
        "m": g.m,
        "max_degree": g.adjacency.iter().map(|m| m.count_ones()).max(),
        "leaves": g.adjacency.iter().filter(|m| m.count_ones() == 1).count(),
        "root_cardinality": exact_result_fields(case, &root).1,
        "cardinality_mode": O::MODE,
        "floor_free_anchors": case.factorized_tree().map(|tree| tree.floor_free_mask.count_ones()),
        "goo": result(case, &greedy)?,
        "ikkbz": inapplicable(tree_reason),
        "ikkbz_six": inapplicable(tree_reason),
        "linearized_dp": inapplicable(tree_reason),
        "sampled_linearized_dp": inapplicable(tree_reason),
        "all_root_interval_dp": inapplicable(tree_reason),
        "cut_linearized_dp": inapplicable(tree_reason),
        "table_left_deep_dp": inapplicable("not_explicit_table"),
        "table_interval_dp": inapplicable("not_explicit_table"),
    });
    if let Some(tree) = calibrated {
        let scores = tree_seeds(g, tree, &mut cards)?;
        for (field, score) in [
            ("ikkbz", &scores.ikkbz),
            ("ikkbz_six", &scores.ikkbz_six),
            ("linearized_dp", &scores.linearized_dp),
            ("sampled_linearized_dp", &scores.sampled_linearized_dp),
            ("all_root_interval_dp", &scores.all_root_interval_dp),
        ] {
            row[field] = result(case, score)?;
        }
        row["cut_linearized_dp"] = match scores.cut_linearized_dp {
            Some(score) => result(case, &score)?,
            None => inapplicable("no_bushy_root_cut"),
        };
    } else if case.cardinality_rows() != 0 {
        let seq = exact_left_deep_order(g, &mut cards)?;
        row["table_left_deep_dp"] = result(case, &left_deep(&seq, &mut cards)?)?;
        row["table_interval_dp"] = result(case, &interval_dp(g, &seq, &mut cards)?)?;
    }
    Ok(row)
}

struct Cards<'a, O> {
    case: &'a PreparedCase<O>,
    cached: HashMap<Mask, BigUint>,
}

impl<O: CardinalityOracle> Cards<'_, O> {
    fn get(&mut self, mask: Mask) -> Result<BigUint, String> {
        match self.cached.entry(mask) {
            Entry::Occupied(entry) => Ok(entry.get().clone()),
            Entry::Vacant(entry) => {
                Ok(entry.insert(self.case.card(mask)?.borrow().clone()).clone())
            }
        }
    }
}

struct Plan {
    cost: BigUint,
    tree: JoinTree,
}

fn result<O: CardinalityOracle>(case: &PreparedCase<O>, plan: &Plan) -> Result<Value, String> {
    if validate_plan(case, &plan.tree)?.scaled_cost != plan.cost {
        return Err(format!(
            "{}: seed cost does not match its witness",
            case.name
        ));
    }
    Ok(
        json!({"status": "evaluated", "value": exact_result_fields(case, &plan.cost).1, "plan": plan.tree.to_json()}),
    )
}

fn inapplicable(reason: &str) -> Value {
    json!({"status": "inapplicable", "reason": reason})
}

fn greedy<O: CardinalityOracle>(g: &Graph, cards: &mut Cards<'_, O>) -> Result<Plan, String> {
    let mut groups: Vec<Option<(Mask, Plan)>> = (0..g.n)
        .map(|v| {
            Some((
                1 << v,
                Plan {
                    cost: BigUint::ZERO,
                    tree: JoinTree::Leaf(v),
                },
            ))
        })
        .collect();
    for _ in 1..g.n {
        let mut best = None;
        for (i, slot) in groups.iter().enumerate() {
            let Some((left, _)) = slot else { continue };
            for (j, slot) in groups.iter().enumerate().skip(i + 1) {
                let Some((right, _)) = slot else { continue };
                if g.crossing(*left, *right) {
                    let cand = (cards.get(left | right)?, i, j);
                    if best.as_ref().is_none_or(|b| &cand < b) {
                        best = Some(cand);
                    }
                }
            }
        }
        let (cost, i, j) = best.expect("connected quotient");
        let (lmask, left) = groups[i].take().unwrap();
        let (rmask, right) = groups[j].take().unwrap();
        groups[i] = Some((lmask | rmask, join(cost, left, right)));
    }
    Ok(groups[0].take().unwrap().1)
}

struct TreeSeeds {
    ikkbz: Plan,
    ikkbz_six: Plan,
    linearized_dp: Plan,
    sampled_linearized_dp: Plan,
    all_root_interval_dp: Plan,
    cut_linearized_dp: Option<Plan>,
}

fn tree_seeds<O: CardinalityOracle>(
    g: &Graph,
    tree: &FactorizedTreeData,
    cards: &mut Cards<'_, O>,
) -> Result<TreeSeeds, String> {
    let mut cherries = Vec::with_capacity(g.m);
    for u in 0..g.n {
        for v in bits(g.adjacency[u]).filter(|&v| v > u) {
            let pair = (1 << u) | (1 << v);
            cherries.push((cards.get(pair)?, u, v));
        }
    }
    cherries.sort_unstable_by(|a, b| (&a.0, a.1, a.2).cmp(&(&b.0, b.1, b.2)));
    let root_costs = (0..g.n)
        .map(|r| {
            let seq = ikkbz_order_from_root_in(tree, g.full, r);
            left_deep(&seq, cards).map(|p| (p.cost, seq))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut six: Vec<_> = cheapest_roots(g.full, &cherries, 6)
        .into_iter()
        .map(|r| &root_costs[r])
        .collect();
    six.sort_by_key(|(cost, _)| cost);
    let best_order = &root_costs.iter().min().expect("nonempty graph").1;
    let ikkbz = left_deep(best_order, cards)?;
    let ikkbz_six = left_deep(&six[0].1, cards)?;
    let linearized_dp = interval_dp(g, best_order, cards)?;
    let sampled_linearized_dp = least_cost(
        six.into_iter()
            .take(2)
            .map(|(_, seq)| interval_dp(g, seq, cards)),
    )?
    .expect("nonempty root shortlist");
    let all_root_interval_dp =
        least_cost(root_costs.iter().map(|(_, seq)| interval_dp(g, seq, cards)))?
            .expect("nonempty root collection");
    let cut_linearized_dp = best_root_cut(g, tree, &cherries, cards)?;
    Ok(TreeSeeds {
        ikkbz,
        ikkbz_six,
        linearized_dp,
        sampled_linearized_dp,
        all_root_interval_dp,
        cut_linearized_dp,
    })
}

fn cheapest_roots(support: Mask, cherries: &[(BigUint, usize, usize)], limit: usize) -> Vec<usize> {
    if support.count_ones() == 1 {
        return bits(support).collect();
    }
    let mut seen: Mask = 0;
    let mut roots = Vec::with_capacity(limit);
    for &(_, u, v) in cherries {
        let edge = (1 << u) | (1 << v);
        if edge & support != edge {
            continue;
        }
        for r in bits(edge & !seen) {
            roots.push(r);
            seen |= 1 << r;
            if roots.len() == limit {
                return roots;
            }
        }
    }
    roots
}

fn best_root_cut<O: CardinalityOracle>(
    g: &Graph,
    tree: &FactorizedTreeData,
    cherries: &[(BigUint, usize, usize)],
    cards: &mut Cards<'_, O>,
) -> Result<Option<Plan>, String> {
    let mut cuts = Vec::new();
    for &(_, u, v) in cherries {
        let left = tree.rooting.side(g.full, u, v);
        let right = g.full ^ left;
        if left.count_ones() >= 2 && right.count_ones() >= 2 {
            cuts.push((cards.get(left)? + cards.get(right)?, u, v, left, right));
        }
    }
    cuts.sort_unstable();
    least_cost(cuts.into_iter().take(6).map(|(_, _, _, left, right)| {
        let mut solve = |support| {
            least_cost(cheapest_roots(support, cherries, 2).into_iter().map(|r| {
                let seq = ikkbz_order_from_root_in(tree, support, r);
                interval_dp(g, &seq, cards)
            }))
            .map(|best| best.expect("tree side has a root"))
        };
        let left = solve(left)?;
        let right = solve(right)?;
        Ok(join(cards.get(g.full)?, left, right))
    }))
}

fn exact_left_deep_order<O: CardinalityOracle>(
    g: &Graph,
    cards: &mut Cards<'_, O>,
) -> Result<Vec<usize>, String> {
    let mut costs: HashMap<Mask, _> = (0..g.n).map(|v| (1 << v, (BigUint::ZERO, v))).collect();
    let mut last = HashMap::new();
    for _ in 1..g.n {
        let mut next = HashMap::new();
        for (support, (cost, final_vertex)) in costs {
            last.insert(support, final_vertex);
            for v in bits(g.frontier(support)) {
                let union = support | (1 << v);
                let cand = (&cost + cards.get(union)?, v);
                match next.entry(union) {
                    Entry::Vacant(entry) => {
                        entry.insert(cand);
                    }
                    Entry::Occupied(mut entry) if &cand < entry.get() => {
                        entry.insert(cand);
                    }
                    Entry::Occupied(_) => {}
                }
            }
        }
        costs = next;
    }
    last.insert(g.full, costs.remove(&g.full).expect("connected graph").1);
    let mut support = g.full;
    let mut order = Vec::with_capacity(g.n);
    while support != 0 {
        let v = last[&support];
        order.push(v);
        support ^= 1 << v;
    }
    order.reverse();
    Ok(order)
}

fn left_deep<O: CardinalityOracle>(
    seq: &[usize],
    cards: &mut Cards<'_, O>,
) -> Result<Plan, String> {
    let mut mask: Mask = 1 << seq[0];
    let mut cost = BigUint::ZERO;
    let mut tree = JoinTree::Leaf(seq[0]);
    for &v in &seq[1..] {
        mask |= 1 << v;
        cost += cards.get(mask)?;
        tree = JoinTree::Join(Box::new(tree), Box::new(JoinTree::Leaf(v)));
    }
    Ok(Plan { cost, tree })
}

fn interval_dp<O: CardinalityOracle>(
    g: &Graph,
    seq: &[usize],
    cards: &mut Cards<'_, O>,
) -> Result<Plan, String> {
    let n = seq.len();
    let mut costs = vec![vec![None; n]; n];
    let mut split = vec![vec![0; n]; n];
    let mut masks = vec![vec![0; n]; n];
    for (i, &v) in seq.iter().enumerate() {
        costs[i][i] = Some(BigUint::ZERO);
        masks[i][i] = 1 << v;
    }
    for len in 2..=n {
        for i in 0..=n - len {
            let j = i + len - 1;
            masks[i][j] = masks[i][j - 1] | (1 << seq[j]);
            let best = (i..j)
                .filter_map(|k| {
                    let left = costs[i][k].as_ref()?;
                    let right = costs[k + 1][j].as_ref()?;
                    g.crossing(masks[i][k], masks[k + 1][j])
                        .then(|| (left + right, k))
                })
                .min();
            if let Some((cost, k)) = best {
                costs[i][j] = Some(cost + cards.get(masks[i][j])?);
                split[i][j] = k;
            }
        }
    }
    let cost = costs[0][n - 1]
        .take()
        .expect("connected prefixes establish interval feasibility");
    Ok(Plan {
        cost,
        tree: interval_tree(seq, &split, 0, n - 1),
    })
}

fn interval_tree(seq: &[usize], split: &[Vec<usize>], i: usize, j: usize) -> JoinTree {
    if i == j {
        return JoinTree::Leaf(seq[i]);
    }
    let k = split[i][j];
    JoinTree::Join(
        Box::new(interval_tree(seq, split, i, k)),
        Box::new(interval_tree(seq, split, k + 1, j)),
    )
}

fn least_cost(
    candidates: impl Iterator<Item = Result<Plan, String>>,
) -> Result<Option<Plan>, String> {
    let mut best: Option<Plan> = None;
    for cand in candidates {
        let cand = cand?;
        if best.as_ref().is_none_or(|b| cand.cost < b.cost) {
            best = Some(cand);
        }
    }
    Ok(best)
}

fn join(card: BigUint, left: Plan, right: Plan) -> Plan {
    Plan {
        cost: card + left.cost + right.cost,
        tree: JoinTree::Join(Box::new(left.tree), Box::new(right.tree)),
    }
}

fn bits(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let bit = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(bit)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ikkbz_matches_exact_left_deep_subset_dp() {
        for (edges, selectivities) in [
            (
                json!([[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]]),
                json!(["1/100", "100", "1/100", "1/7", "2"]),
            ),
            (
                json!([[0, 1], [1, 2], [1, 3], [3, 4], [3, 5]]),
                json!(["1/13", "4", "2/7", "1/3", "1/17"]),
            ),
            (
                json!([[0, 1], [0, 2], [0, 3], [0, 4], [0, 5]]),
                json!(["1/7", "1/7", "1/7", "1/7", "1/7"]),
            ),
        ] {
            let input = json!({"cases": [{
                "name": "fixture", "n": 6, "m": 5, "edges": edges,
                "base_cards": ["7", "19/2", "1", "9/7", "2", "13"],
                "edge_selectivities": selectivities
            }]})
            .to_string();
            let root: InputRoot = serde_json::from_str(&input).unwrap();
            let PreparedInput::Factorized(case) =
                PreparedInput::prepare(root.cases.into_iter().next().unwrap()).unwrap()
            else {
                panic!("expected factorized fixture");
            };
            let mut cards = Cards {
                case: &case,
                cached: HashMap::new(),
            };
            let seq = exact_left_deep_order(&case.graph, &mut cards).unwrap();
            let exact = left_deep(&seq, &mut cards).unwrap();
            let row = audit(&case).unwrap();
            assert_eq!(
                row["ikkbz"]["value"],
                exact_result_fields(&case, &exact.cost).1
            );
        }
    }

    #[test]
    fn interval_dp_recovers_two_cherry_plan_on_four_vertex_path() {
        let input =
            br#"{"cases":[{"name":"two-cherry path","n":4,"m":3,"edges":[[0,1],[1,2],[2,3]],
            "base_cards":["10","10","10","10"],"edge_selectivities":["1/100","100","1/100"]}]}"#;
        let root: InputRoot = serde_json::from_slice(input).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(root.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected factorized fixture");
        };
        let row = audit(&case).unwrap();
        assert_eq!(row["ikkbz"]["value"], "1101");
        assert_eq!(row["linearized_dp"]["value"], "102");
        assert_eq!(row["cut_linearized_dp"]["value"], "102");
        assert_eq!(row["table_left_deep_dp"]["status"], "inapplicable");
    }

    #[test]
    fn table_tree_is_not_ikkbz_applicable() {
        let root: InputRoot = serde_json::from_str(include_str!("../example_path3.json")).unwrap();
        let PreparedInput::Table(case) =
            PreparedInput::prepare(root.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected table fixture");
        };
        let row = audit(&case).unwrap();
        assert_eq!(row["ikkbz"]["status"], "inapplicable");
        assert_eq!(row["linearized_dp"]["status"], "inapplicable");
        assert_eq!(row["table_left_deep_dp"]["value"], "8");
        assert_eq!(row["table_interval_dp"]["value"], "8");
    }

    #[test]
    fn active_floor_prevents_claiming_genuine_ikkbz() {
        let input = br#"{"cases":[{"name":"floored path","n":3,"m":2,"edges":[[0,1],[1,2]],
            "base_cards":["1","1","1"],"edge_selectivities":["1/8","1/8"],"card_floor":"1"}]}"#;
        let root: InputRoot = serde_json::from_slice(input).unwrap();
        let PreparedInput::Factorized(case) =
            PreparedInput::prepare(root.cases.into_iter().next().unwrap()).unwrap()
        else {
            panic!("expected factorized fixture");
        };
        let row = audit(&case).unwrap();
        assert_eq!(row["goo"]["value"], "2");
        assert_eq!(row["ikkbz"]["reason"], "active_floor");
        assert_eq!(row["linearized_dp"]["reason"], "active_floor");
    }
}

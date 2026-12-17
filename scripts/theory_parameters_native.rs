---cargo
[package]
edition = "2021"

[dependencies]
num-bigint = "=0.4.8"
num-integer = "=0.1.47"
num-traits = "=0.2.19"
# Unlike the solver lockfile, a fresh single-file resolution cannot use yanked serde 1.0.229.
serde = { version = "=1.0.228", features = ["derive"] }
serde_json = "=1.0.154"
---
//! Read prepared benchmark cases and measure their native seed state without running the search.
#![allow(dead_code)]
#![recursion_limit = "256"]

#[path = "../solver/src/bushy_ikkbz.rs"]
mod bushy_ikkbz;
#[path = "../solver/src/cardinality/mod.rs"]
mod cardinality;
#[path = "../solver/src/model.rs"]
mod model;

mod support_bnb {
    use num_traits::CheckedSub;
    include!("../solver/src/support_bnb.rs");

    pub(super) fn measure<O: CardinalityOracle>(case: &PreparedCase<O>) -> Result<Value, String> {
        let mut search = Search::<O, false> {
            case,
            config: BUSHY_IKKBZ,
            index: MaskMap::default(),
            nodes: Vec::new(),
            cherries: Vec::new(),
            edge_lams: Vec::new(),
            deadline: SearchDeadline::new(Instant::now(), None),
            work: Work::default(),
            chain_cache: HashMap::default(),
            is_path: case.graph.adjacency.iter().all(|m| m.count_ones() <= 2),
        };
        search.initialize_cherries().map_err(input_error)?;
        let (source, upper, plan) = seed(&mut search)?;
        let plan_value = validate_plan(case, &plan)?.scaled_cost;
        if plan_value > upper {
            return Err(format!(
                "{}: seed label is below its realized plan",
                case.name
            ));
        }
        let exact = |value: &BigUint| case.original_value(value).to_string_exact();
        let root = case.card(case.graph.full)?.borrow().clone();
        let cherries: Vec<_> = search
            .cherries
            .iter()
            .map(|&(mask, id)| (mask, exact(&search.nodes[id].card)))
            .collect();
        let tree = case.factorized_tree();
        let raw = tree.map(|tree| tree_core(&search, tree, case.graph.full, &upper, &root));
        let residual = tree
            .map(|tree| -> Result<Value, String> {
                let (support, sum_lambda) =
                    bushy_ikkbz::expanding_kernel(&case.graph, tree, case.graph.full);
                let root_r = case.card(support)?.borrow().clone();
                let cap = ((&upper - &root) + &root_r)
                    .min(upper.checked_sub(&sum_lambda).unwrap_or_default());
                Ok(json!({
                    "support": support,
                    "cap": exact(&cap),
                    "root_cardinality": exact(&root_r),
                    "peeled_lambda_sum": exact(&sum_lambda),
                    "core": tree_core(&search, tree, support, &cap, &root_r),
                }))
            })
            .transpose()?;
        Ok(json!({
            "name": case.name,
            "upper": exact(&upper),
            "seed_plan_value": exact(&plan_value),
            "root_cardinality": exact(&root),
            "budget_source": source,
            "cherries": cherries,
            "core": raw,
            "residual": residual,
        }))
    }

    fn seed<O: CardinalityOracle>(
        search: &mut Search<'_, O, false>,
    ) -> Result<(&'static str, BigUint, JoinTree), String> {
        let case = search.case;
        if let Some((center, leaves)) = case.exact_star_leaf_order() {
            let mut mask = 1u64 << center;
            let mut plan = JoinTree::Leaf(center);
            let mut upper = BigUint::ZERO;
            for &leaf in leaves {
                mask |= 1u64 << leaf;
                upper += case.card(mask)?.borrow();
                plan = JoinTree::Join(Box::new(plan), Box::new(JoinTree::Leaf(leaf)));
            }
            return Ok(("star-optimum", upper, plan));
        }
        if case.factorized_tree().is_some() && search.is_path {
            let first = case
                .graph
                .adjacency
                .iter()
                .position(|m| m.count_ones() <= 1)
                .expect("path endpoint");
            let mut order = vec![first];
            while order.len() < case.graph.n {
                let mut next = case.graph.adjacency[*order.last().unwrap()];
                if order.len() > 1 {
                    next &= !(1u64 << order[order.len() - 2]);
                }
                order.push(next.trailing_zeros() as usize);
            }
            let (upper, plan) = search
                .linearized_dp_on_seq(&order)
                .map_err(input_error)?
                .expect("connected path");
            return Ok(("path-optimum", upper, plan));
        }
        let root = search.greedy().map_err(input_error)?;
        let source = if case.factorized_tree().is_none() {
            "table-goo"
        } else if case.graph.n < 8 {
            "tree-small-goo"
        } else {
            search.seed_linearized_dp().map_err(input_error)?;
            "native-goo-lindp-one-cut"
        };
        let upper = search.greedy_value(root).clone();
        Ok((source, upper, search.plan(root, true)))
    }

    fn contracting_counts(
        tree: &crate::cardinality::FactorizedTreeData,
        support: u64,
    ) -> (usize, usize) {
        let mut edges = std::collections::HashSet::new();
        let mut arcs = 0;
        for (u, neighbors) in tree.adj_q.iter().enumerate() {
            if support & (1u64 << u) == 0 {
                continue;
            }
            for (v, q) in neighbors {
                let edge = (1u64 << u) | (1u64 << v);
                if edge & support == edge && q.numerator < q.denominator {
                    arcs += 1;
                    edges.insert(edge);
                }
            }
        }
        (edges.len(), arcs)
    }

    fn tree_core<O: CardinalityOracle>(
        search: &Search<'_, O, false>,
        tree: &crate::cardinality::FactorizedTreeData,
        support: u64,
        cap: &BigUint,
        card: &BigUint,
    ) -> Value {
        let rem = cap.checked_sub(card).unwrap_or_default();
        let (contracting_edges, contracting_arcs) = contracting_counts(tree, support);
        let Some(active) = bushy_ikkbz::compute_active_core(
            &search.case.graph,
            tree,
            support,
            &search.cherries,
            |id| &search.nodes[id].card,
            &rem,
        ) else {
            return json!({"size": 0, "chain_lengths": [], "contracting_edges": contracting_edges, "contracting_arcs": contracting_arcs});
        };
        let mut anchors = active.core_mask;
        let mut lengths = Vec::new();
        while anchors != 0 {
            let anchor = anchors.trailing_zeros() as usize;
            anchors &= anchors - 1;
            let heavy = bushy_ikkbz::anchor_heavy_mask(
                &search.case.graph,
                support,
                active.core_mask,
                anchor,
            );
            if heavy != 0 {
                let chain = bushy_ikkbz::chain_for_anchor(tree, anchor, heavy);
                lengths.push(chain.len());
            }
        }
        json!({"size": active.core_mask.count_ones(), "chain_lengths": lengths, "contracting_edges": contracting_edges, "contracting_arcs": contracting_arcs})
    }

    fn input_error(error: Stop) -> String {
        match error {
            Stop::Input(message) => message,
            Stop::Timeout => unreachable!("parameter measurement has no time limit"),
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    use model::{InputCase, PreparedInput};
    use std::io::{BufRead, Write};

    let mut output = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line?;
        let case: InputCase = serde_json::from_str(&line)?;
        let row = match PreparedInput::prepare(case)? {
            PreparedInput::Table(case) => support_bnb::measure(&case)?,
            PreparedInput::Factorized(case) => support_bnb::measure(&case)?,
        };
        serde_json::to_writer(&mut output, &row)?;
        writeln!(output)?;
        output.flush()?;
    }
    Ok(())
}

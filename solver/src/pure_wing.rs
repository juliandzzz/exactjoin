//! Contract fixed operands before scheduling the remaining cherries.

use std::collections::HashSet;

use super::{
    admits, anchor_forests, bit, cuts, linear_cherry, search_pairs, vertices, CherryResult, Graph,
    JoinTree, Mask, OperandFilters, PairMode, Prefixes, Rational, TreeView, Work,
};
use num_bigint::BigUint;

pub(super) fn search(
    tree: TreeView<'_>,
    support: Mask,
    seeds: [Mask; 3],
    incumbent: &BigUint,
    card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    work: &mut Work<'_>,
    filter: OperandFilters<'_>,
) -> Result<CherryResult, String> {
    let mut result = CherryResult {
        best: None,
        complete: true,
    };
    let root_cost = card(support)?;
    if incumbent <= &root_cost {
        return Ok(result);
    }
    let seed_costs = [card(seeds[0])?, card(seeds[1])?, card(seeds[2])?];
    let unavoidable = &root_cost + &seed_costs[0] + &seed_costs[1] + &seed_costs[2];
    if *incumbent <= unavoidable {
        return Ok(result);
    }
    let Some(wings) = pure_wings(tree, support, seeds, work) else {
        result.complete = false;
        return Ok(result);
    };
    let mut seen = HashSet::new();
    for wing in wings {
        let [a, b] = wing.others;
        let reserve = &root_cost + &seed_costs[a] + &seed_costs[b];
        for operand in wing.prefixes {
            let cap = result.best.as_ref().map_or(incumbent, |(cost, _)| cost);
            if *cap <= unavoidable {
                return Ok(result);
            }
            if !work.take_candidate() {
                result.complete = false;
                return Ok(result);
            }
            let seed = seeds[wing.seed];
            if !filter.admits_junction(operand) || !seen.insert((seed, operand)) {
                continue;
            }
            let operand_cap = cap - &reserve;
            let operand_root = if operand == seed {
                seed_costs[wing.seed].clone()
            } else {
                card(operand)?
            };
            let Some((cost, plan)) = linear_cherry(
                tree.adj_q,
                operand,
                seed,
                &operand_root,
                &operand_cap,
                card,
                None,
            )?
            else {
                continue;
            };
            let finished = search_contracted_operand(
                tree,
                support,
                operand,
                [seeds[a], seeds[b]],
                (cost, plan),
                cap,
                card,
                work,
                filter,
            )?;
            if let Some(best) = finished.best {
                result.best = Some(best);
            }
            if !finished.complete {
                result.complete = false;
                return Ok(result);
            }
        }
    }
    Ok(result)
}

pub(super) fn search_lowest(
    graph: &Graph,
    tree: TreeView<'_>,
    support: Mask,
    seeds: [Mask; 3],
    operands: &[Mask],
    incumbent: &BigUint,
    card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    work: &mut Work<'_>,
) -> Result<CherryResult, String> {
    let mut result = CherryResult {
        best: None,
        complete: true,
    };
    if operands.is_empty() {
        return Ok(result);
    }
    let root_cost = card(support)?;
    let seed_costs = [card(seeds[0])?, card(seeds[1])?, card(seeds[2])?];
    let unavoidable = &root_cost + &seed_costs[0] + &seed_costs[1] + &seed_costs[2];
    let mut seen = HashSet::new();
    for &operand in operands {
        let cap = result.best.as_ref().map_or(incumbent, |(cost, _)| cost);
        if *cap <= unavoidable {
            break;
        }
        if !work.take_candidate() {
            result.complete = false;
            break;
        }
        if operand & !support != 0 {
            continue;
        }
        let Some(i) = seeds.iter().position(|&seed| operand & seed == seed) else {
            continue;
        };
        let others = [(i + 1) % 3, (i + 2) % 3];
        if others.iter().any(|&j| operand & seeds[j] != 0)
            || !graph.connected(operand)
            || !seen.insert(operand)
        {
            continue;
        }
        // The known child next meets a sibling containing another seed. Its union
        // with that sibling can still append singletons before meeting the third seed.
        let reserve = &root_cost + &seed_costs[others[0]] + &seed_costs[others[1]];
        let operand_root = if operand == seeds[i] {
            seed_costs[i].clone()
        } else {
            card(operand)?
        };
        let Some(witness) = linear_cherry(
            tree.adj_q,
            operand,
            seeds[i],
            &operand_root,
            &(cap - &reserve),
            card,
            None,
        )?
        else {
            continue;
        };
        let finished = search_contracted_operand(
            tree,
            support,
            operand,
            others.map(|j| seeds[j]),
            witness,
            cap,
            card,
            work,
            OperandFilters::default(),
        )?;
        if let Some(best) = finished.best {
            result.best = Some(best);
        }
        if !finished.complete {
            result.complete = false;
            break;
        }
    }
    Ok(result)
}

fn search_contracted_operand(
    tree: TreeView<'_>,
    support: Mask,
    operand: Mask,
    remaining: [Mask; 2],
    (cost, plan): (BigUint, JoinTree),
    cap: &BigUint,
    card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    work: &mut Work<'_>,
    filter: OperandFilters<'_>,
) -> Result<CherryResult, String> {
    let minor = Minor::contract(tree, support, operand, card)?;
    let lifted = |mask| admits(filter.supports, minor.lift_support(mask));
    // Without the token the selected H2 child still has one physical seed. With it,
    // that child expands to two seeds and is not subject to the one-seed mark.
    let junction = |mask| mask & bit(minor.token) != 0 || admits(filter.junctions, mask);
    let minor_filter = OperandFilters {
        supports: filter.supports.map(|_| &lifted as &dyn Fn(Mask) -> bool),
        junctions: filter.junctions.map(|_| &junction as &dyn Fn(Mask) -> bool),
    };
    let finished = search_pairs(
        minor.view(),
        minor.support,
        Some(remaining),
        &(cap - &cost),
        |mask| card(minor.lift_support(mask)),
        work,
        PairMode::Exact(minor_filter),
    )?;
    Ok(CherryResult {
        best: finished.best.map(|(minor_cost, minor_plan)| {
            (cost + minor_cost, minor.expand_plan(minor_plan, plan))
        }),
        complete: finished.complete,
    })
}

struct Wing {
    seed: usize,
    others: [usize; 2],
    prefixes: Prefixes,
}

fn pure_wings(
    tree: TreeView<'_>,
    support: Mask,
    seeds: [Mask; 3],
    work: &mut Work<'_>,
) -> Option<Vec<Wing>> {
    let cuts = cuts(tree.adjacency, support);
    let mut wings = Vec::new();
    for cut in &cuts {
        if !work.take_work() {
            return None;
        }
        if seeds.contains(&cut.edge()) {
            continue;
        }
        for (side, endpoint) in [
            (cut.component, cut.inside),
            (support ^ cut.component, cut.outside),
        ] {
            let mut here = (0..seeds.len()).filter(|&i| seeds[i] & side == seeds[i]);
            let Some(seed) = here.next() else { continue };
            if here.next().is_some() {
                continue;
            }
            // A cut separating the required vertices lies on their unique connecting hull.
            let required = seeds[seed] | bit(endpoint);
            let mut mandatory = required;
            for edge in &cuts {
                let intersection = edge.component & required;
                if intersection != 0 && intersection != required {
                    mandatory |= edge.edge();
                }
            }
            let forests = anchor_forests(tree.adjacency, side, mandatory);
            wings.push(Wing {
                seed,
                others: [(seed + 1) % 3, (seed + 2) % 3],
                prefixes: Prefixes::new(tree.adj_q, mandatory, &forests),
            });
        }
    }
    // Menus store one mask per local block, not one mask per tuple. Across all cuts
    // they take O(|support|²) space; the candidate cap bounds the visited tuple set.
    wings.sort_by_key(|wing| wing.prefixes.indices.end);
    Some(wings)
}

struct Minor {
    support: Mask,
    token: usize,
    operand: Mask,
    adjacency: Vec<Mask>,
    adj_q: Vec<Vec<(usize, Rational)>>,
}

impl Minor {
    fn contract(
        tree: TreeView<'_>,
        support: Mask,
        operand: Mask,
        card: &mut impl FnMut(Mask) -> Result<BigUint, String>,
    ) -> Result<Self, String> {
        let token = operand.trailing_zeros() as usize;
        let outside = support ^ operand;
        let support = outside | bit(token);
        let mut adj_q = vec![Vec::new(); tree.adj_q.len()];
        for u in vertices(outside) {
            for (v, q) in &tree.adj_q[u] {
                if operand & bit(*v) != 0 {
                    // The common scale cancels: P(L ∪ {u}) / P({u}) = P(L) f_uv.
                    let q_token = Rational::new(card(operand | bit(u))?, card(bit(u))?)?;
                    adj_q[u].push((token, q_token));
                } else if outside & bit(*v) != 0 {
                    adj_q[u].push((*v, q.clone()));
                }
            }
        }
        for u in vertices(operand) {
            for (v, q) in &tree.adj_q[u] {
                if outside & bit(*v) != 0 {
                    adj_q[token].push((*v, q.clone()));
                }
            }
        }
        let adjacency = adj_q
            .iter()
            .map(|row| row.iter().fold(0, |mask, (v, _)| mask | bit(*v)))
            .collect();
        Ok(Self {
            support,
            token,
            operand,
            adjacency,
            adj_q,
        })
    }

    fn view(&self) -> TreeView<'_> {
        TreeView {
            adjacency: &self.adjacency,
            adj_q: &self.adj_q,
        }
    }

    fn lift_support(&self, support: Mask) -> Mask {
        if support & bit(self.token) == 0 {
            support
        } else {
            support | self.operand
        }
    }

    fn expand_plan(&self, plan: JoinTree, operand: JoinTree) -> JoinTree {
        fn replace(plan: JoinTree, token: usize, operand: &mut Option<JoinTree>) -> JoinTree {
            match plan {
                JoinTree::Leaf(v) if v == token => operand.take().expect("unique contracted leaf"),
                JoinTree::Leaf(_) => plan,
                JoinTree::Join(a, b) => {
                    super::join(replace(*a, token, operand), replace(*b, token, operand))
                }
            }
        }
        let mut operand = Some(operand);
        let plan = replace(plan, self.token, &mut operand);
        debug_assert!(operand.is_none());
        plan
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::fixture;
    use super::*;

    #[test]
    fn contraction_preserves_every_boundary_factor_and_ignores_outside_support() {
        let case = fixture(
            &[[0, 1], [1, 2], [2, 3], [2, 4], [1, 5]],
            &["5", "2", "11", "7", "13", "17"],
            &["1/5", "1/2", "2", "1/5", "3"],
        );
        let tree = TreeView {
            adjacency: &case.graph.adjacency,
            adj_q: &case.factorized_tree().unwrap().adj_q,
        };
        let minor = Minor::contract(tree, 0b11111, 0b111, &mut |mask| case.card(mask)).unwrap();
        assert_eq!(minor.support, 0b11001);
        assert_eq!(minor.adjacency[0], bit(3) | bit(4));
        assert_eq!(minor.lift_support(bit(0) | bit(4)), 0b10111);
        assert_eq!(
            minor.adj_q[0]
                .iter()
                .map(|(v, q)| (*v, q.to_string_exact()))
                .collect::<Vec<_>>(),
            vec![(3, "14".to_owned()), (4, "13/5".to_owned())]
        );
        assert_eq!(minor.adj_q[3][0].0, 0);
        assert_eq!(minor.adj_q[3][0].1.to_string_exact(), "22");
        assert_eq!(minor.adj_q[4][0].0, 0);
        assert_eq!(minor.adj_q[4][0].1.to_string_exact(), "11/5");
    }
}

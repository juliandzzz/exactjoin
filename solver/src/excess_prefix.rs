//! Root-only lower certificate for floor-clipped factorized cardinalities.
//! Apart from the root, every join pays the floor plus nonnegative excess.
//! Two cherries pay for disjoint edges; a single cherry can only grow by
//! connected singleton appends. Keep unresolved prefixes in the lower bound.

use super::cardinality::{CardinalityOracle, FactorizedOracle};
use super::model::{Graph, JoinTree, Mask, PreparedCase, SearchDeadline};
use num_bigint::BigUint;
use num_traits::Zero;
use std::cmp::Reverse;
use std::collections::{hash_map::Entry, BinaryHeap, HashMap};

const MAX_EXPANSIONS: usize = 4096;
const MAX_PREFIX: u32 = 6;

pub(super) struct Outcome {
    pub lower: BigUint,
    pub improvement: Option<(BigUint, JoinTree)>,
    pub reads: u64,
}

pub(super) fn search<O: CardinalityOracle>(
    case: &PreparedCase<O>,
    root_card: &BigUint,
    incumbent: &BigUint,
    deadline: &SearchDeadline,
) -> Option<Outcome> {
    let (floor, oracle) = case.floored_product()?;
    let n = case.graph.n;
    if n < 4 {
        return None;
    }
    let baseline = root_card + floor * (n - 2);
    if incumbent <= &baseline {
        debug_assert_eq!(incumbent, &baseline);
        return Some(Outcome {
            lower: incumbent.clone(),
            improvement: None,
            reads: 0,
        });
    }
    let mut trial = Trial {
        graph: &case.graph,
        scale: &case.scale,
        oracle,
        floor,
        deadline: deadline.slice(10),
        best: incumbent - &baseline,
        plan: None,
        reads: 0,
    };
    let lower = trial.run(MAX_EXPANSIONS);
    debug_assert!(lower <= trial.best);
    Some(Outcome {
        lower: &baseline + lower,
        improvement: trial.plan.map(|plan| (baseline + trial.best, plan)),
        reads: trial.reads,
    })
}

struct Trial<'a> {
    graph: &'a Graph,
    scale: &'a BigUint,
    oracle: &'a FactorizedOracle,
    floor: &'a BigUint,
    deadline: SearchDeadline,
    best: BigUint,
    plan: Option<JoinTree>,
    reads: u64,
}

#[derive(Default)]
struct Frontier {
    queue: BinaryHeap<Reverse<(BigUint, Reverse<u32>, Mask)>>,
    // Future charges depend only on support, not on how the prefix was built.
    best_paid: HashMap<Mask, (BigUint, Mask)>,
}

impl Frontier {
    fn offer(&mut self, mask: Mask, prev: Mask, paid: BigUint) {
        match self.best_paid.entry(mask) {
            Entry::Occupied(mut old) => {
                if paid >= old.get().0 {
                    return;
                }
                old.insert((paid.clone(), prev));
            }
            Entry::Vacant(slot) => {
                slot.insert((paid.clone(), prev));
            }
        }
        self.queue
            .push(Reverse((paid, Reverse(mask.count_ones()), mask)));
    }

    fn plan(&self, mask: Mask) -> JoinTree {
        if mask.is_power_of_two() {
            return leaf(mask);
        }
        let prev = self.best_paid[&mask].1;
        append(self.plan(prev), mask ^ prev)
    }
}

fn leaf(bit: Mask) -> JoinTree {
    JoinTree::Leaf(bit.trailing_zeros() as usize)
}

fn append(plan: JoinTree, bit: Mask) -> JoinTree {
    JoinTree::Join(Box::new(plan), Box::new(leaf(bit)))
}

impl Trial<'_> {
    fn product(&mut self, mask: Mask) -> BigUint {
        self.reads += 1;
        self.oracle.scaled_product(mask, self.scale)
    }

    fn excess(&mut self, mask: Mask) -> BigUint {
        let raw = self.product(mask);
        if raw > *self.floor {
            raw - self.floor
        } else {
            BigUint::ZERO
        }
    }

    fn seed(&mut self, frontier: &mut Frontier) -> Option<BigUint> {
        let mut edges = Vec::new();
        for (u, &neighbors) in self.graph.adjacency.iter().enumerate() {
            let bit: Mask = 1 << u;
            let mut left = neighbors & (bit - 1);
            while left != 0 {
                if self.deadline.reached_now() {
                    return None;
                }
                let mask = bit | (left & left.wrapping_neg());
                left &= left - 1;
                let paid = self.excess(mask);
                if paid <= self.best {
                    edges.push((paid, mask));
                }
            }
        }
        edges.sort_unstable();
        let mut pair = self.best.clone();
        for (i, (paid, mask)) in edges.iter().enumerate() {
            if self.deadline.reached_now() {
                return None;
            }
            // The first disjoint partner is the cheapest one to the right.
            if paid < &pair {
                if let Some((other, _)) = edges[i + 1..].iter().find(|(_, m)| m & mask == 0) {
                    pair = pair.min(paid + other);
                }
            }
            frontier.offer(*mask, mask & (mask - 1), paid.clone());
        }
        Some(pair)
    }

    fn run(&mut self, limit: usize) -> BigUint {
        let mut frontier = Frontier::default();
        let Some(mut lower) = self.seed(&mut frontier) else {
            return BigUint::ZERO;
        };
        for _ in 0..limit {
            let Some(Reverse((paid, Reverse(size), mask))) = frontier.queue.pop() else {
                break;
            };
            if self.deadline.reached_now() {
                return lower.min(paid).min(self.best.clone());
            }
            if paid >= self.best {
                break;
            }
            let (known, prev) = &frontier.best_paid[&mask];
            if paid != *known {
                continue;
            }
            let stop = size >= MAX_PREFIX || size as usize == self.graph.n - 1;
            let hit_floor = if size == 2 {
                paid.is_zero()
            } else {
                paid == frontier.best_paid[prev].0
            };
            if stop || hit_floor {
                self.finish(&frontier, mask, paid.clone());
                if self.best == paid && lower >= paid {
                    return paid;
                }
            }
            if stop {
                lower = lower.min(paid);
                continue;
            }
            // A floor hit is not absorbing. Only a complete expansion can
            // replace this prefix by its children in the unresolved frontier.
            let mut next = self.graph.frontier(mask);
            while next != 0 {
                if self.deadline.reached_now() {
                    return lower.min(paid);
                }
                let child = mask | (next & next.wrapping_neg());
                next &= next - 1;
                let cost = &paid + self.excess(child);
                if cost < self.best {
                    frontier.offer(child, mask, cost);
                }
            }
        }
        // Charges pruned against a tightened incumbent are covered by best.
        if let Some(Reverse((paid, _, _))) = frontier.queue.pop() {
            lower = lower.min(paid);
        }
        lower.min(self.best.clone())
    }

    fn finish(&mut self, frontier: &Frontier, start: Mask, mut paid: BigUint) {
        let mut mask = start;
        let mut tail = Vec::new();
        while !(self.graph.full ^ mask).is_power_of_two() {
            let mut candidates = self.graph.frontier(mask);
            let mut cheapest = None;
            while candidates != 0 {
                if self.deadline.reached_now() {
                    return;
                }
                let child = mask | (candidates & candidates.wrapping_neg());
                candidates &= candidates - 1;
                let offer = (self.product(child), child);
                if cheapest.as_ref().is_none_or(|old| offer < *old) {
                    cheapest = Some(offer);
                }
            }
            let (raw, child) = cheapest.expect("connected graph has a frontier");
            if raw > *self.floor {
                paid += raw - self.floor;
                if paid >= self.best {
                    return;
                }
            }
            tail.push(child ^ mask);
            mask = child;
        }
        // The last append pays C(V), already in the baseline.
        tail.push(self.graph.full ^ mask);
        self.best = paid;
        self.plan = Some(tail.into_iter().fold(frontier.plan(start), append));
    }
}

#[cfg(test)]
mod tests {
    use super::super::model::{validate_plan, PreparedInput};
    use super::*;
    use serde_json::json;
    use std::time::{Duration, Instant};

    fn path(factors: [&str; 3], floor: Option<&str>) -> PreparedCase<FactorizedOracle> {
        let json = json!({
            "name": "prefix-path", "n": 4, "m": 3,
            "edges": [[0, 1], [1, 2], [2, 3]],
            "base_cards": vec!["1"; 4], "edge_selectivities": factors,
            "card_floor": floor,
        })
        .to_string();
        let input = serde_json::from_str(&json).unwrap();
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!()
        };
        case
    }

    fn probe(case: &PreparedCase<FactorizedOracle>, upper: u32) -> Option<Outcome> {
        search(
            case,
            &case.card(case.graph.full).unwrap(),
            &(&case.scale * upper),
            &SearchDeadline::new(Instant::now(), None),
        )
    }

    #[test]
    fn baseline_tie_needs_no_edges_and_zero_floor_skips_search() {
        let case = path(["1/2"; 3], Some("2"));
        let result = probe(&case, 6).unwrap();
        assert_eq!(result.lower, &case.scale * 6u32);
        assert!(result.improvement.is_none());
        assert_eq!(result.reads, 0);
        for floor in [None, Some("0")] {
            assert!(probe(&path(["1/2"; 3], floor), 6).is_none());
        }
    }

    #[test]
    fn expanding_after_floor_hit_improves_and_certifies() {
        // The middle cherry costs 1 (raw 1/2). Both possible triples exceed
        // the floor. Replacing the right extension with the left saves 1/2.
        let case = path(["3", "1/2", "4"], Some("1"));
        let result = probe(&case, 9).unwrap();
        let (cost, plan) = result.improvement.unwrap();
        assert_eq!(case.original_value(&cost).to_string_exact(), "17/2");
        assert_eq!(result.lower, cost);
        assert_eq!(validate_plan(&case, &plan).unwrap().scaled_cost, cost);
    }

    #[test]
    fn exact_tie_retains_incumbent() {
        let case = path(["3", "1/2", "3"], Some("1"));
        let result = probe(&case, 7).unwrap();
        assert_eq!(result.lower, &case.scale * 7u32);
        assert!(result.improvement.is_none());
    }

    #[test]
    fn two_disjoint_cherries_bound_the_root_even_when_all_triples_cost_more() {
        let case = path(["1", "20", "1"], Some("1"));
        let result = probe(&case, 41).unwrap();
        assert_eq!(result.lower, &case.scale * 22u32);
        assert!(result.improvement.is_none());
    }

    #[test]
    fn interrupted_frontier_cannot_certify_an_unexplored_extension() {
        let case = path(["3", "1/2", "4"], Some("1"));
        let root = case.card(case.graph.full).unwrap();
        let expired = SearchDeadline::new(Instant::now(), Some(Duration::ZERO));
        let result = search(&case, &root, &(&case.scale * 9u32), &expired).unwrap();
        assert_eq!(result.lower, &case.scale * 8u32);
        assert!(result.improvement.is_none());
        assert_eq!(result.reads, 0);

        assert!(trial(&case, 1).run(0).is_zero());
    }

    fn trial(case: &PreparedCase<FactorizedOracle>, budget: u32) -> Trial<'_> {
        let (floor, oracle) = case.floored_product().unwrap();
        Trial {
            graph: &case.graph,
            scale: &case.scale,
            oracle,
            floor,
            deadline: SearchDeadline::new(Instant::now(), None),
            best: &case.scale * budget,
            plan: None,
            reads: 0,
        }
    }

    #[test]
    fn cheapest_edge_can_include_the_highest_native_bit() {
        let n = Mask::BITS as usize;
        let mut factors = vec!["2".to_owned(); n - 1];
        factors[n - 2] = "0".to_owned();
        let input = super::super::model::InputCase {
            name: "high-bit-cherry".to_owned(),
            n,
            m: n - 1,
            edges: (1..n).map(|v| [v - 1, v]).collect(),
            base_cards: Some(vec!["1".to_owned(); n]),
            edge_selectivities: Some(factors),
            card_floor: Some("1".to_owned()),
            ..Default::default()
        };
        let PreparedInput::Factorized(case) = PreparedInput::prepare(input).unwrap() else {
            unreachable!()
        };
        let mut probe = trial(&case, 1);
        assert_eq!(probe.run(1), BigUint::ZERO);
        let checked = validate_plan(&case, &probe.plan.unwrap()).unwrap();
        assert_eq!(checked.scaled_cost, &case.scale * (n - 1));
    }

    #[test]
    fn work_cap_keeps_a_better_witness_but_not_a_false_certificate() {
        // Upper 31: the right edge, then 20, then 10. The first, leftmost
        // edge improves to 21, but the disjoint pair costs only 12.
        let case = path(["1/2", "20", "1"], Some("1"));
        let mut probe = trial(&case, 31 - 12);
        assert!(probe.run(1).is_zero());
        assert_eq!(probe.best, &case.scale * 9u32);
        let checked = validate_plan(&case, &probe.plan.unwrap()).unwrap();
        assert_eq!(checked.scaled_cost, &case.scale * 21u32);
    }
}

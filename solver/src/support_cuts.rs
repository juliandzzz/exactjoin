use super::super::model::{Graph, Mask, SearchDeadline};

pub(super) fn connected_cuts<const COUNT: bool>(
    graph: &Graph,
    support: Mask,
    deadline: &mut SearchDeadline,
    visits: &mut u64,
) -> Option<Vec<(Mask, Mask)>> {
    let anchor = low(support);
    let mut result = Vec::new();
    let mut seen = 0;
    if tree_cuts::<COUNT>(graph, support, anchor, 0, &mut seen, &mut result, visits).is_some() {
        return Some(result);
    }
    result.clear();
    let mut todo = vec![(support ^ anchor, 0)];
    while let Some((right, fixed)) = todo.pop() {
        if deadline.expired() {
            return None;
        }
        if COUNT {
            *visits += 1;
        }
        let mut remaining = right;
        while remaining != 0 {
            let start = low(remaining);
            let block = component(graph, remaining, start);
            remaining ^= block;
            if fixed & !block != 0 {
                continue;
            }
            let left = support ^ block;
            let grow = graph.neighbors(left) & block & !fixed;
            if grow == 0 {
                result.push((left, block));
            } else {
                let bit = low(grow);
                todo.push((block, fixed | bit));
                if block != bit {
                    todo.push((block ^ bit, fixed));
                }
            }
        }
    }
    Some(result)
}

fn tree_cuts<const COUNT: bool>(
    graph: &Graph,
    support: Mask,
    at: Mask,
    parent: Mask,
    seen: &mut Mask,
    cuts: &mut Vec<(Mask, Mask)>,
    visits: &mut u64,
) -> Option<Mask> {
    if COUNT {
        *visits += 1;
    }
    if *seen & at != 0 {
        return None;
    }
    *seen |= at;
    let mut subtree = at;
    let mut children = graph.adjacency[at.trailing_zeros() as usize] & support & !parent;
    while children != 0 {
        let bit = low(children);
        children ^= bit;
        subtree |= tree_cuts::<COUNT>(graph, support, bit, at, seen, cuts, visits)?;
    }
    if parent != 0 {
        cuts.push((support ^ subtree, subtree));
    }
    Some(subtree)
}

fn component(graph: &Graph, within: Mask, start: Mask) -> Mask {
    let mut found = start;
    let mut todo = start;
    while todo != 0 {
        let bit = low(todo);
        todo ^= bit;
        let news = graph.adjacency[bit.trailing_zeros() as usize] & within & !found;
        found |= news;
        todo |= news;
    }
    found
}

#[inline]
fn low(mask: Mask) -> Mask {
    mask & mask.wrapping_neg()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::time::Instant;

    #[test]
    fn connected_cuts_use_the_top_bit_in_tree_and_cyclic_supports() {
        let n = Mask::BITS as usize;
        let mut edges: Vec<_> = (1..n).map(|v| [v - 1, v]).collect();
        let path = Graph::new(n, &edges, edges.len()).unwrap();
        let mut deadline = SearchDeadline::new(Instant::now(), None);
        let mut got = connected_cuts::<false>(&path, path.full, &mut deadline, &mut 0).unwrap();
        got.sort_unstable();
        let expect: Vec<_> = (1..n)
            .map(|k| {
                let left = (Mask::from(1u8) << k) - 1;
                (left, path.full ^ left)
            })
            .collect();
        assert_eq!(got, expect);

        edges.push([n - 3, n - 1]);
        let graph = Graph::new(n, &edges, edges.len()).unwrap();
        let [a, b, c] = [n - 3, n - 2, n - 1].map(|v| Mask::from(1u8) << v);
        let mut got = connected_cuts::<false>(&graph, a | b | c, &mut deadline, &mut 0).unwrap();
        got.sort_unstable();
        assert_eq!(got, vec![(a, b | c), (a | b, c), (a | c, b)]);
    }

    #[test]
    fn induced_connected_cuts_equal_exhaustive_enumeration() {
        let mut checked = 0;
        for n in 2..=5 {
            let all: Vec<_> = (0..n)
                .flat_map(|u| (u + 1..n).map(move |v| [u, v]))
                .collect();
            for topology in 0..1usize << all.len() {
                let edges: Vec<_> = all
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| topology & (1 << i) != 0)
                    .map(|(_, e)| *e)
                    .collect();
                let Ok(graph) = Graph::new(n, &edges, edges.len()) else {
                    continue;
                };
                for support in 1..=graph.full {
                    if support.count_ones() < 2 || !graph.connected(support) {
                        continue;
                    }
                    let expect: BTreeSet<_> = (1..support)
                        .filter_map(|left| {
                            let right = support ^ left;
                            (left & !support == 0
                                && left & low(support) != 0
                                && graph.connected(left)
                                && graph.connected(right))
                            .then_some((left, right))
                        })
                        .collect();
                    let got = connected_cuts::<true>(
                        &graph,
                        support,
                        &mut SearchDeadline::new(Instant::now(), None),
                        &mut 0,
                    )
                    .unwrap();
                    assert_eq!(got.len(), expect.len(), "{support} in {edges:?}");
                    assert_eq!(got.into_iter().collect::<BTreeSet<_>>(), expect);
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, 12506);
    }
}

//! All-start IKKBZ on one induced support. Each directed component is
//! normalized once, and all compound arithmetic shares a denominator. This
//! avoids reducing two large rationals at every merge, for every start.

use num_bigint::BigUint;

use super::super::bushy_ikkbz::{FlatBlock, Measure};
use super::{check, vertices, FactorizedTreeData, Mask, SearchDeadline, Stop};

struct Chains<'a> {
    tree: &'a FactorizedTreeData,
    support: Mask,
    blocks: Vec<FlatBlock>,
    // A chain is a nonempty sequence of block IDs, indexed by oriented edge.
    chains: Vec<Vec<usize>>,
}

impl Chains<'_> {
    fn children(&mut self, u: usize, parent: Option<usize>) -> Vec<usize> {
        let tree = self.tree;
        let mut pool = Vec::new();
        for &(v, ref q) in &tree.adj_q[u] {
            if Some(v) == parent || self.support & (1 << v) == 0 {
                continue;
            }
            let idx = if tree.rooting.parent[v] == u {
                v
            } else {
                tree.n + u
            };
            if self.chains[idx].is_empty() {
                let children = self.children(v, Some(u));
                let mut block = FlatBlock::single(v, q);
                let mut tail = children.as_slice();
                while let Some((&id, rest)) = tail.split_first() {
                    let next = &self.blocks[id];
                    if next.rank_cmp(&block).is_gt() {
                        break;
                    }
                    block.append(next);
                    tail = rest;
                }
                self.chains[idx].push(self.blocks.len());
                self.chains[idx].extend_from_slice(tail);
                self.blocks.push(block);
            }
            pool.extend_from_slice(&self.chains[idx]);
        }
        // Merge already sorted child chains, preserving precedence on ties.
        pool.sort_by(|&a, &b| self.blocks[a].rank_cmp(&self.blocks[b]));
        pool
    }
}

pub(super) fn price(
    tree: &FactorizedTreeData,
    support: Mask,
    starts: Mask,
    scale: &BigUint,
    deadline: &SearchDeadline,
    best: &mut Option<(BigUint, Vec<usize>)>,
) -> Result<(), Stop> {
    let mut chains = Chains {
        tree,
        support,
        blocks: Vec::with_capacity(2 * tree.n),
        chains: vec![Vec::new(); 2 * tree.n],
    };
    for start in vertices(starts) {
        check(deadline)?;
        let sequence = chains.children(start, None);
        let mut measure = Measure::start(&tree.raw_bases[start]);
        for &id in &sequence {
            measure.append(&chains.blocks[id].measure);
        }
        let cost = measure.charge(scale);
        if best.as_ref().is_none_or(|(price, _)| cost < *price) {
            let mut order = vec![start];
            for id in sequence {
                order.extend_from_slice(&chains.blocks[id].verts);
            }
            *best = Some((cost, order));
        }
    }
    Ok(())
}

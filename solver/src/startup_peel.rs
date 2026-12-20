//! Truncated envelope for a run of singleton peels ending at a bushy join.
use super::{
    check, vertices, BigUint, CardinalityOracle, Cards, Class, Exit, FactorizedTreeData, HashMap,
    Mask, Stop, CLASSES,
};

const DEPTH: usize = 12;

fn minimize(best: &mut Option<BigUint>, candidate: BigUint) {
    if best.as_ref().is_none_or(|x| candidate < *x) {
        *best = Some(candidate);
    }
}

// One minimizing anchored support for each exact deletion count. On a
// product tree the crossing factor is fixed and positive, so each side
// may be minimized independently before convolution.
struct Anchors {
    support: Mask,
    depth: usize,
    sides: HashMap<(usize, usize), Vec<Mask>>,
}

impl Anchors {
    fn side<O: CardinalityOracle>(
        &mut self,
        u: usize,
        parent: usize,
        cards: &mut Cards<O>,
    ) -> Result<Vec<Mask>, Stop> {
        if let Some(row) = self.sides.get(&(u, parent)) {
            return Ok(row.clone());
        }
        let mut row = vec![1 << u];
        cards.get(row[0])?;
        for v in vertices(cards.case.graph.adjacency[u] & self.support & !(1 << parent)) {
            check(cards.deadline)?;
            let mut child = self.side(v, u, cards)?;
            // If not truncated, the last nonempty entry retains one vertex.
            if child.len() <= self.depth {
                child.push(0);
            }
            let mut merged = vec![0; (self.depth + 1).min(row.len() + child.len() - 1)];
            for (i, &a) in row.iter().enumerate() {
                for (j, &b) in child.iter().take(self.depth + 1 - i).enumerate() {
                    let mask = a | b;
                    cards.get(mask)?;
                    let old = &mut merged[i + j];
                    if *old == 0 || cards.cache[&mask] < cards.cache[old] {
                        *old = mask;
                    }
                }
            }
            row = merged;
        }
        self.sides.insert((u, parent), row.clone());
        Ok(row)
    }
}

fn score(exits: &[Exit; 4], k: Class, size: u32, p: &BigUint) -> Option<BigUint> {
    if !k.fits(size) {
        return None;
    }
    exits[k as usize].price(size, p)
}

#[derive(Default)]
struct Layer {
    tail: Option<BigUint>,
    split: [Option<BigUint>; 2],
}

pub(super) fn envelope<O: CardinalityOracle>(
    tree: &FactorizedTreeData,
    cards: &mut Cards<O>,
    exits: &[Exit; 4],
    support: Mask,
) -> Result<[Option<BigUint>; 2], Stop> {
    let size = support.count_ones();
    let depth = DEPTH.min(size as usize - 4);
    let mut anchors = Anchors {
        support,
        depth,
        sides: HashMap::new(),
    };
    let mut layers: Vec<Layer> = (0..=depth).map(|_| Layer::default()).collect();
    for u in vertices(support) {
        let v = tree.rooting.parent[u];
        if u == v || support & (1 << v) == 0 {
            continue;
        }
        check(cards.deadline)?;
        let left = anchors.side(u, v, cards)?;
        let right = anchors.side(v, u, cards)?;
        for (i, &a) in left.iter().enumerate() {
            for (j, &b) in right.iter().take(depth + 1 - i).enumerate() {
                let layer = &mut layers[i + j];
                minimize(&mut layer.tail, cards.get(a | b)?.clone());
                if a.is_power_of_two() || b.is_power_of_two() {
                    continue;
                }
                for l in CLASSES {
                    let Some(x) = score(exits, l, a.count_ones(), &cards.cache[&a]) else {
                        continue;
                    };
                    for r in CLASSES {
                        if let Some(y) = score(exits, r, b.count_ones(), &cards.cache[&b]) {
                            minimize(&mut layer.split[l.combine(r) as usize - 2], &x + y);
                        }
                    }
                }
            }
        }
    }
    // For each horizon either the first junction was earlier, or we paid
    // all prior tails and still owe a full residual. Max over horizons:
    // the cheapest residuals need not be nested.
    Ok(std::array::from_fn(|index| {
        let k = [Class::Two, Class::Many][index];
        let mut result = BigUint::ZERO;
        let mut paid = BigUint::ZERO;
        let mut junction: Option<BigUint> = None;
        for (t, layer) in layers.iter().enumerate() {
            let p = layer
                .tail
                .as_ref()
                .expect("a tree retains a connected residual");
            let mut bound = junction.clone();
            if let Some(front) = score(exits, k, size - t as u32, p) {
                minimize(&mut bound, &paid + front);
            }
            result = result.max(bound?);
            paid += p;
            if let Some(split) = &layer.split[index] {
                minimize(&mut junction, &paid + split);
            }
        }
        Some(result)
    }))
}

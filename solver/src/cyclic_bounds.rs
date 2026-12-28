//! Certificates for connected supports. No induced support is assumed to be a tree.
use super::cardinality::ExactTableOracle;
use super::model::{Graph, Mask, Rational};
use num_bigint::BigUint;

pub(crate) struct Certificates {
    expanding_to: Vec<Mask>,
    // Sorted by (lower bound, endpoints) for Kruskal on an induced support.
    edges: Vec<(BigUint, Mask)>,
    pub table_rows_read: u64,
    pub table_extension_reads: u64,
}

impl Certificates {
    /// An incomplete table is not evidence that an unlisted extension is expanding.
    pub fn from_table(graph: &Graph, cards: &ExactTableOracle) -> Self {
        let mut expanding_to = graph.adjacency.clone();
        let pairs = graph_edges(graph);
        let mut minima = vec![None; pairs.len()];
        let mut complete = (0..graph.n).all(|v| cards.contains_key(&(1 << v)));
        let mut extension_reads = 0;
        for (&mask, value) in cards {
            for (i, &pair) in pairs.iter().enumerate() {
                if pair & mask == pair && minima[i].is_none_or(|old| value < old) {
                    minima[i] = Some(value);
                }
            }
            let mut frontier = graph.frontier(mask);
            while frontier != 0 {
                let bit = frontier & frontier.wrapping_neg();
                frontier ^= bit;
                extension_reads += 1;
                let Some(larger) = cards.get(&(mask | bit)) else {
                    complete = false;
                    continue;
                };
                let v = bit.trailing_zeros() as usize;
                let parents = graph.adjacency[v] & mask;
                if parents.is_power_of_two() && larger < value {
                    expanding_to[v] &= !parents;
                }
            }
        }
        if !complete {
            expanding_to.fill(0);
        }
        let mut edges = pairs
            .into_iter()
            .zip(minima)
            .map(|(pair, min)| {
                let lower = if complete {
                    min.expect("complete table contains each edge").clone()
                } else {
                    BigUint::ZERO
                };
                (lower, pair)
            })
            .collect::<Vec<_>>();
        edges.sort_unstable();
        Self {
            expanding_to,
            edges,
            table_rows_read: cards.len() as u64,
            table_extension_reads: extension_reads,
        }
    }

    pub fn from_product<'a>(
        graph: &Graph,
        bases: &[Rational],
        edge_factor: impl Fn(usize, usize) -> &'a Rational,
        scale: &BigUint,
        floor: Option<&BigUint>,
    ) -> Self {
        let pairs = graph_edges(graph);
        let endpoints = |pair: Mask| (pair.trailing_zeros() as usize, pair.ilog2() as usize);
        // Optional factors below one give a lower envelope even with cycles and zeros.
        let mut envelope = scale.clone();
        for f in bases.iter().chain(pairs.iter().map(|&pair| {
            let (u, v) = endpoints(pair);
            edge_factor(u, v)
        })) {
            if f.numerator < f.denominator {
                envelope = envelope * &f.numerator / &f.denominator;
            }
        }
        let mut edges = Vec::with_capacity(pairs.len());
        let mut expanding_to = vec![0; graph.n];
        for pair in pairs {
            let (u, v) = endpoints(pair);
            let f = edge_factor(u, v);
            for (leaf, parent) in [(u, v), (v, u)] {
                if &bases[leaf].numerator * &f.numerator
                    >= &bases[leaf].denominator * &f.denominator
                {
                    expanding_to[leaf] |= 1 << parent;
                }
            }
            let mut lower = envelope.clone();
            for factor in [&bases[u], &bases[v], f] {
                if factor.numerator > factor.denominator {
                    lower = lower * &factor.numerator / &factor.denominator;
                }
            }
            if let Some(floor) = floor {
                lower = lower.max(floor.clone());
            }
            edges.push((lower, pair));
        }
        edges.sort_unstable();
        Self {
            expanding_to,
            edges,
            table_rows_read: 0,
            table_extension_reads: 0,
        }
    }

    /// Remove one certified pendant vertex at a time; stop before the kernel is a singleton.
    pub fn kernel(&self, graph: &Graph, mut support: Mask) -> (Mask, BigUint) {
        let mut surplus = BigUint::ZERO;
        while support.count_ones() > 2 {
            let mut remaining = support;
            let mut removed = false;
            while remaining != 0 {
                let bit = remaining & remaining.wrapping_neg();
                remaining ^= bit;
                let v = bit.trailing_zeros() as usize;
                let neighbor = graph.adjacency[v] & support;
                if neighbor.is_power_of_two() && self.expanding_to[v] & neighbor != 0 {
                    let pair = bit | neighbor;
                    surplus += &self
                        .edges
                        .iter()
                        .find(|(_, e)| *e == pair)
                        .expect("graph edge")
                        .0;
                    support ^= bit;
                    removed = true;
                    break;
                }
            }
            if !removed {
                break;
            }
        }
        (support, surplus)
    }

    /// Minimum weight of an (n-2)-edge forest plus a mandatory cherry upgrade.
    /// Equality with this relaxation is not required: the actual plan supplies a feasible forest.
    pub fn forest_excess<'a>(
        &self,
        support: Mask,
        mut cherry_card: impl FnMut(Mask) -> &'a BigUint,
    ) -> BigUint {
        debug_assert!(support.count_ones() >= 3);
        let mut components: [u8; Mask::BITS as usize] = std::array::from_fn(|i| i as u8);
        fn root(components: &[u8], mut i: usize) -> usize {
            while components[i] as usize != i {
                i = components[i] as usize;
            }
            i
        }
        let mut needed = support.count_ones() - 2;
        let mut weight = BigUint::ZERO;
        let mut upgrade: Option<BigUint> = None;
        for (lam, pair) in &self.edges {
            if pair & support != *pair {
                continue;
            }
            let delta = cherry_card(*pair) - lam;
            if upgrade.as_ref().is_none_or(|d| delta < *d) {
                upgrade = Some(delta);
            }
            if needed > 0 {
                let u = root(&components, pair.trailing_zeros() as usize);
                let v = root(&components, pair.ilog2() as usize);
                if u != v {
                    components[u] = v as u8;
                    weight += lam;
                    needed -= 1;
                }
            }
        }
        debug_assert_eq!(needed, 0);
        weight + upgrade.expect("connected nonsingleton support")
    }
}

fn graph_edges(graph: &Graph) -> Vec<Mask> {
    let mut pairs = Vec::with_capacity(graph.m);
    for u in 0..graph.n {
        let bit: Mask = 1 << u;
        let mut higher = graph.adjacency[u] & !(bit | (bit - 1));
        while higher != 0 {
            let v = higher & higher.wrapping_neg();
            higher ^= v;
            pairs.push(bit | v);
        }
    }
    pairs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cyclic_certificates_index_highest_vertex() {
        let n = Mask::BITS as usize;
        let mut edges: Vec<_> = (0..n - 1).map(|v| [v, v + 1]).collect();
        edges.push([0, n - 1]);
        let graph = Graph::new(n, &edges, edges.len()).unwrap();
        let one = BigUint::from(1u8);
        let unit = Rational::one();
        let cert =
            Certificates::from_product(&graph, &vec![unit.clone(); n], |_, _| &unit, &one, None);
        // This induced path has both edges incident to the highest vertex.
        let high_edge = (1 << (n - 2)) | (1 << (n - 1));
        let support = high_edge | 1;
        assert_eq!(cert.forest_excess(support, |_| &one), one);
        assert_eq!(cert.kernel(&graph, support), (high_edge, one));
    }

    #[test]
    fn table_bounds_charge_a_forest_and_require_contextual_expansion() {
        // Triangle ABC, pendant D--A. Uniform cards overcharge if all edges are paid.
        let g = Graph::new(4, &[[0, 1], [1, 2], [2, 0], [0, 3]], 4).unwrap();
        let mut table = ExactTableOracle::new();
        for s in 1..=g.full {
            if g.connected(s) {
                table.insert(s, BigUint::from(1u8));
            }
        }
        let cert = Certificates::from_table(&g, &table);
        let one = BigUint::from(1u8);
        let unit = |_| &one;
        assert_eq!(cert.forest_excess(7, unit), 1u8.into());
        assert_eq!(cert.forest_excess(15, unit), 2u8.into());
        assert_eq!(cert.kernel(&g, 15), (7, 1u8.into()));
        // A counterexample to checking expansion only at the singleton parent.
        table.insert(3, 5u8.into());
        table.insert(11, 0u8.into());
        assert_eq!(Certificates::from_table(&g, &table).kernel(&g, 15).0, 15);
        table.remove(&11);
        assert_eq!(Certificates::from_table(&g, &table).kernel(&g, 15).0, 15);
    }

    #[test]
    fn disjoint_cherries_are_exact_even_when_cheapest_edges_form_a_triangle() {
        use super::super::bushy_ikkbz::min_disjoint_cherry_pair;
        let weights = [1u32, 2, 3, 9].map(BigUint::from);
        let edges = [(3, 0), (5, 1), (6, 2), (9, 3)];
        assert_eq!(min_disjoint_cherry_pair(7, &edges, |i| &weights[i]), None);
        assert_eq!(
            min_disjoint_cherry_pair(15, &edges, |i| &weights[i]),
            Some(12u8.into())
        );
    }

    #[test]
    fn greedy_cherry_matching_overcharges_a_bushy_cycle() {
        use super::super::bushy_ikkbz::min_disjoint_cherry_pair;
        // AB=1 blocks both weight-2 edges; greedily adding CD would cost 101.
        let weights = [1u32, 2, 2, 100].map(BigUint::from);
        let edges = [(0b0011, 0), (0b0101, 1), (0b1010, 2), (0b1100, 3)];
        assert_eq!(
            min_disjoint_cherry_pair(15, &edges, |i| &weights[i]),
            Some(BigUint::from(4u8))
        );
    }
}

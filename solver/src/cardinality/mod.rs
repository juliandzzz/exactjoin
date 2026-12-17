mod tree_product;

pub(crate) use self::tree_product::FactorizedTreeData;
use self::tree_product::TreeProduct;
use super::cyclic_bounds::Certificates;
use super::model::{Graph, Mask, Rational};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::borrow::Borrow;
use std::collections::HashMap;

pub(crate) trait CardinalityOracle {
    const MODE: &'static str;
    type Value<'a>: Borrow<BigUint>
    where
        Self: 'a;

    fn card(&self, support: Mask, scale: &BigUint) -> Option<Self::Value<'_>>;
    fn table_rows(&self) -> usize;

    fn cyclic_certificates(&self, graph: &Graph, scale: &BigUint) -> Option<Certificates>;

    fn floored_product(&self) -> Option<(&BigUint, &FactorizedOracle)> {
        None
    }

    fn cyclic_product(&self) -> Option<&GeneralProduct> {
        None
    }

    #[inline]
    fn floor_free_cyclic_product(&self) -> bool {
        false
    }

    #[inline]
    fn exact_star_leaf_order(&self) -> Option<(usize, &[usize])> {
        None
    }

    #[inline]
    fn factorized_tree(&self) -> Option<&FactorizedTreeData> {
        None
    }
}

pub(crate) type ExactTableOracle = HashMap<Mask, BigUint>;

impl CardinalityOracle for ExactTableOracle {
    const MODE: &'static str = "exact-table";
    type Value<'a> = &'a BigUint;

    fn cyclic_certificates(&self, graph: &Graph, _scale: &BigUint) -> Option<Certificates> {
        Some(Certificates::from_table(graph, self))
    }

    #[inline]
    fn card(&self, support: Mask, _scale: &BigUint) -> Option<&BigUint> {
        self.get(&support)
    }

    fn table_rows(&self) -> usize {
        self.len()
    }
}

#[derive(Debug)]
pub(crate) struct FactorizedOracle {
    product: FactorizedProduct,
    scaled_floor: Option<BigUint>,
}

#[derive(Debug)]
enum FactorizedProduct {
    Tree(TreeProduct),
    General(GeneralProduct),
}

#[derive(Debug)]
pub(crate) struct GeneralProduct {
    uniform_edge: Option<Rational>,
    vertices: Vec<Rational>,
    forward_edges: Vec<ForwardEdges>,
}

#[derive(Debug, Default)]
struct ForwardEdges {
    targets: Mask,
    factors: Vec<Rational>,
}

impl FactorizedOracle {
    pub(crate) fn new(
        bases: &[String],
        edges: &[[usize; 2]],
        selectivities: &[String],
        floor: Option<&str>,
    ) -> Result<(Self, BigUint), String> {
        let mut vertices = Vec::with_capacity(bases.len());
        for (index, text) in bases.iter().enumerate() {
            let factor =
                Rational::parse(text).map_err(|err| format!("base_cards[{index}]: {err}"))?;
            vertices.push(factor);
        }
        let mut parsed_edges = Vec::with_capacity(edges.len());
        for (index, (&edge, text)) in edges.iter().zip(selectivities).enumerate() {
            let factor = Rational::parse(text)
                .map_err(|err| format!("edge_selectivities[{index}]: {err}"))?;
            parsed_edges.push((edge, factor));
        }
        let floor = floor
            .map(|text| Rational::parse(text).map_err(|err| format!("card_floor: {err}")))
            .transpose()?;

        Ok(Self::from_rationals(vertices, parsed_edges, floor))
    }

    pub(crate) fn from_rationals(
        vertices: Vec<Rational>,
        parsed_edges: Vec<([usize; 2], Rational)>,
        floor: Option<Rational>,
    ) -> (Self, BigUint) {
        // PreparedInput guarantees a connected simple graph before building its oracle.
        let (product, scale) = if parsed_edges.len() + 1 == vertices.len() {
            let (tree, scale) = TreeProduct::new(vertices, parsed_edges, floor.as_ref());
            (FactorizedProduct::Tree(tree), scale)
        } else {
            let (general, scale) = GeneralProduct::new(vertices, parsed_edges, floor.as_ref());
            (FactorizedProduct::General(general), scale)
        };
        let scaled_floor = floor.map(|value| value.numerator * (&scale / value.denominator));
        (
            Self {
                product,
                scaled_floor,
            },
            scale,
        )
    }

    pub(crate) fn scaled_product(&self, support: Mask, scale: &BigUint) -> BigUint {
        match &self.product {
            FactorizedProduct::Tree(tree) => tree.scaled_product(support),
            FactorizedProduct::General(general) => general.scaled_product(support, scale),
        }
    }
}

impl GeneralProduct {
    pub(crate) fn bases(&self) -> &[Rational] {
        &self.vertices
    }

    /// On a known edge, `None` represents an omitted unit selectivity.
    pub(crate) fn edge_factor(&self, u: usize, v: usize) -> Option<&Rational> {
        let outgoing = &self.forward_edges[u.min(v)];
        let bit = (1 as Mask) << u.max(v);
        (outgoing.targets & bit != 0).then(|| {
            let rank = (outgoing.targets & (bit - 1)).count_ones() as usize;
            &outgoing.factors[rank]
        })
    }

    pub(crate) fn leaf_multiplier(&self, parent: usize, leaf: usize) -> Rational {
        let base = &self.vertices[leaf];
        let Some(factor) = self.edge_factor(parent, leaf) else {
            return base.clone();
        };
        Rational::new(
            &base.numerator * &factor.numerator,
            &base.denominator * &factor.denominator,
        )
        .expect("product of positive denominators")
    }

    fn new(
        vertices: Vec<Rational>,
        edges: Vec<([usize; 2], Rational)>,
        floor: Option<&Rational>,
    ) -> (Self, BigUint) {
        // Check before dropping unit selectivities; mixed unit/non-unit cliques are asymmetric.
        let n = vertices.len();
        let uniform_edge = (n >= 3
            && edges.len() == n * (n - 1) / 2
            && vertices.iter().all(|b| b == &vertices[0])
            && edges.iter().all(|(_, f)| f == &edges[0].1))
        .then(|| edges[0].1.clone());
        let mut scale: BigUint = vertices.iter().map(|factor| &factor.denominator).product();
        let mut by_source = vec![Vec::new(); vertices.len()];
        for ([u, v], factor) in edges {
            if factor.numerator.is_one() && factor.denominator.is_one() {
                continue;
            }
            scale *= &factor.denominator;
            by_source[u.min(v)].push((u.max(v), factor));
        }
        let forward_edges = by_source
            .into_iter()
            .map(|mut neighbors| {
                neighbors.sort_unstable_by_key(|(target, _)| *target);
                let mut forward = ForwardEdges::default();
                forward.factors.reserve_exact(neighbors.len());
                for (target, factor) in neighbors {
                    forward.targets |= 1 << target;
                    forward.factors.push(factor);
                }
                forward
            })
            .collect();

        // The product of all input denominators is divisible by any subset product denominator.
        if let Some(floor) = floor {
            scale = scale.lcm(&floor.denominator);
        }
        (
            Self {
                vertices,
                forward_edges,
                uniform_edge,
            },
            scale,
        )
    }

    fn scaled_product(&self, support: Mask, scale: &BigUint) -> BigUint {
        if let Some(edge) = &self.uniform_edge {
            // Also used by independent plan recosting: no O(k²) edge rescan per join.
            let k = support.count_ones();
            let pairs = k * k.saturating_sub(1) / 2;
            let base = &self.vertices[0];
            let den = base.denominator.pow(k) * edge.denominator.pow(pairs);
            return (scale / den) * base.numerator.pow(k) * edge.numerator.pow(pairs);
        }
        let mut numerator = BigUint::one();
        let mut denominator = BigUint::one();
        let mut remaining = support;
        while remaining != 0 {
            let source = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            let base = &self.vertices[source];
            if base.numerator.is_zero() {
                return BigUint::zero();
            }
            if !base.numerator.is_one() {
                numerator *= &base.numerator;
            }
            if !base.denominator.is_one() {
                denominator *= &base.denominator;
            }

            let outgoing = &self.forward_edges[source];
            let mut targets = remaining & outgoing.targets;
            while targets != 0 {
                let target = targets & targets.wrapping_neg();
                targets &= targets - 1;
                let rank = (outgoing.targets & (target - 1)).count_ones() as usize;
                let factor = &outgoing.factors[rank];
                if factor.numerator.is_zero() {
                    return BigUint::zero();
                }
                if !factor.numerator.is_one() {
                    numerator *= &factor.numerator;
                }
                if !factor.denominator.is_one() {
                    denominator *= &factor.denominator;
                }
            }
        }
        if !denominator.is_one() {
            numerator *= scale / denominator;
        } else if !scale.is_one() {
            numerator *= scale;
        }
        numerator
    }
}

impl CardinalityOracle for FactorizedOracle {
    const MODE: &'static str = "factorized-exact";
    type Value<'a> = BigUint;

    fn card(&self, support: Mask, scale: &BigUint) -> Option<BigUint> {
        let product = self.scaled_product(support, scale);
        Some(match &self.scaled_floor {
            Some(minimum) if *minimum > product => minimum.clone(),
            _ => product,
        })
    }

    fn table_rows(&self) -> usize {
        0
    }

    fn cyclic_certificates(&self, graph: &Graph, scale: &BigUint) -> Option<Certificates> {
        let FactorizedProduct::General(general) = &self.product else {
            return None;
        };
        let one = Rational::one();
        Some(Certificates::from_product(
            graph,
            &general.vertices,
            |u, v| general.edge_factor(u, v).unwrap_or(&one),
            scale,
            self.scaled_floor.as_ref(),
        ))
    }

    fn floored_product(&self) -> Option<(&BigUint, &FactorizedOracle)> {
        self.scaled_floor
            .as_ref()
            .filter(|f| !f.is_zero())
            .map(|f| (f, self))
    }

    fn cyclic_product(&self) -> Option<&GeneralProduct> {
        match &self.product {
            FactorizedProduct::Tree(_) => None,
            FactorizedProduct::General(product) => Some(product),
        }
    }

    #[inline]
    fn floor_free_cyclic_product(&self) -> bool {
        matches!(self.product, FactorizedProduct::General(_))
            && self.scaled_floor.as_ref().is_none_or(BigUint::is_zero)
    }

    #[inline]
    fn exact_star_leaf_order(&self) -> Option<(usize, &[usize])> {
        match &self.product {
            FactorizedProduct::Tree(tree) => tree.exact_star_leaf_order(),
            FactorizedProduct::General(_) => None,
        }
    }

    #[inline]
    fn factorized_tree(&self) -> Option<&FactorizedTreeData> {
        match &self.product {
            FactorizedProduct::Tree(tree) => Some(tree.factorized_tree()),
            FactorizedProduct::General(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uniform_formula_matches_ordinary_edge_products() {
        let n = 8;
        let edges: Vec<_> = (0..n).flat_map(|i| (0..i).map(move |j| [i, j])).collect();
        for (b, f) in [
            ("0", "3"),
            ("3", "0"),
            ("3/2", "1/4"),
            ("3/7", "2"),
            ("7/3", "1"),
        ] {
            let (mut oracle, scale) = FactorizedOracle::new(
                &vec![b.into(); n],
                &edges,
                &vec![f.into(); edges.len()],
                Some("1/3"),
            )
            .unwrap();
            let FactorizedProduct::General(product) = &mut oracle.product else {
                unreachable!()
            };
            let masks = 1..(1 << n);
            let fast: Vec<_> = masks
                .clone()
                .map(|m| product.scaled_product(m, &scale))
                .collect();
            assert!(product.uniform_edge.take().is_some());
            for (mask, expected) in masks.zip(fast) {
                assert_eq!(product.scaled_product(mask, &scale), expected);
            }
        }
    }

    #[test]
    fn factorized_products_preserve_high_end_factors() {
        let n = Mask::BITS as usize;
        let (u, v, w) = (n - 3, n - 2, n - 1);
        let mut bases = vec!["1".to_owned(); n];
        bases[v] = "3".to_owned();
        bases[w] = "3".to_owned();
        let mut edges: Vec<_> = (0..w).map(|i| [i, i + 1]).collect();
        let mut factors = vec!["1".to_owned(); edges.len()];
        factors[u] = "1/2".to_owned();
        factors[v] = "2/5".to_owned();

        let (tree, scale) = FactorizedOracle::new(&bases, &edges, &factors, Some("1/10")).unwrap();
        let high_edge = (1 << v) | (1 << w);
        assert_eq!(tree.card(high_edge, &scale).unwrap() * 5u8, scale * 18u8);
        let tree_data = tree.factorized_tree().unwrap();
        assert_eq!(tree_data.floor_free_mask, Mask::MAX);
        assert_ne!(tree_data.expanding_to[v] & (1 << w), 0);
        assert!(!tree.floor_free_cyclic_product());

        // Source u has two non-identity outgoing factors; target w has rank 1.
        edges.push([w, u]);
        factors.push("5/7".to_owned());
        let triangle = high_edge | (1 << u);
        for (floor, expected) in [(None, true), (Some("0"), true), (Some("2"), false)] {
            let (oracle, scale) = FactorizedOracle::new(&bases, &edges, &factors, floor).unwrap();
            assert_eq!(oracle.floor_free_cyclic_product(), expected);
            let card = oracle.card(triangle, &scale).unwrap();
            if expected {
                assert_eq!(card * 7u8, scale * 9u8);
            } else {
                assert_eq!(card, scale * 2u8);
            }
        }
    }
}

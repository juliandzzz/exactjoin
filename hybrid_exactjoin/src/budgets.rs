use super::Query;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

fn prefix(mut values: Vec<BigInt>) -> Vec<BigInt> {
    values.sort_unstable();
    let mut out = vec![BigInt::zero()];
    for v in values {
        out.push(out.last().unwrap() + v);
    }
    out
}

impl Query {
    /// Offline necessary, not sufficient, (binary cherries, leaf atoms, total
    /// atoms) triples under a strict cap. Computes all proper leaf tariffs.
    pub fn budgets(&self, cap: &BigRational) -> Vec<(usize, usize, usize)> {
        let n = self.full.count_ones() as usize;
        let bound = self.threshold(cap);
        let root = &self.pay[self.full];
        if n < 3 {
            let cost = if n == 2 { root.clone() } else { BigInt::zero() };
            return (cost < bound)
                .then_some((usize::from(n == 2), 0, 0))
                .into_iter()
                .collect();
        }
        let mut out = Vec::new();
        let full = self.rank[self.full] > 0 && root + self.leaf_work(self.full) < bound;
        if full {
            out.push((0, 1, 1));
        }
        let mut pairs = Vec::new();
        let mut atoms = Vec::new();
        let mut cyclic = Vec::new();
        for &s in &self.supports {
            if s == self.full {
                continue;
            }
            if s.count_ones() == 2 {
                pairs.push(self.pay[s].clone());
            }
            if s.count_ones() >= 3 && self.rank[s] > 0 {
                cyclic.push(s);
                atoms.push(&self.pay[s] + self.leaf_work(s));
            }
        }
        let disjoint = cyclic.iter().any(|s| cyclic.iter().any(|t| s & t == 0));
        let prefix_atoms = prefix(atoms);
        for (b, p) in prefix(pairs).iter().take(n / 2 + 1).enumerate() {
            for (h, w) in prefix_atoms.iter().take((n - 2 * b) / 3 + 1).enumerate() {
                if b + h == 0 || h >= 2 && !disjoint {
                    continue;
                }
                for a in h..=self.rank[self.full].min((n - 1 - b) / 2) {
                    if root + p + w + &self.scale * (a - h) >= bound {
                        break;
                    }
                    if !full || (b, h, a) != (0, 1, 1) {
                        out.push((b, h, a));
                    }
                }
            }
        }
        out
    }
}

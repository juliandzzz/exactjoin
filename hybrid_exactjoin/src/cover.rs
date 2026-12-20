//! Exact fractional edge-cover pricing on the exposed child columns.

use crate::{MAX_SITES, bits};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::One;

/// Ceiling of the minimum joint product. The caller validates prices >= 1
/// and nonempty row masks on at most `MAX_SITES` columns.
pub fn tariff(prices: &[BigRational], rows: &[usize]) -> BigInt {
    // A unit-price column can take weight one for free. Singleton rows
    // force weight one, charged once even if multiple traces pin it.
    let mut pins = 0;
    for (i, price) in prices.iter().enumerate() {
        if price.is_one() {
            pins |= 1 << i;
        }
    }
    for &row in rows {
        if row.is_power_of_two() {
            pins |= row;
        }
    }
    let mut core: Vec<_> = rows.iter().copied().filter(|r| r & pins == 0).collect();
    minimize(&mut core);
    let fixed = product(prices, pins);
    if core.len() <= 1 {
        let mut work = fixed;
        if let Some(&row) = core.first() {
            work *= bits(row).map(|i| &prices[i]).min().expect("nonempty trace");
        }
        return ceil_root(work, 1);
    }

    let active = core.iter().fold(0, |mask, row| mask | row);
    let mut search = Covers {
        prices,
        rows: &core,
        fixed,
        best: None,
    };
    search.visit(active, active);
    search.best.expect("finite cover has an optimal vertex")
}

fn product(prices: &[BigRational], mask: usize) -> BigRational {
    bits(mask).map(|i| &prices[i]).product()
}

fn ceil_root(work: BigRational, degree: u32) -> BigInt {
    // z^degree < work iff z^degree <= ceil(work) - 1.
    let (numerator, denominator) = work.into_raw();
    let ceiling = numerator.div_ceil(&denominator);
    if degree == 1 {
        ceiling
    } else {
        (ceiling - 1u8).nth_root(degree) + 1u8
    }
}

fn minimize(rows: &mut Vec<usize>) {
    // Every strict subset precedes its supersets in integer order.
    rows.sort_unstable();
    let mut kept = 0;
    for i in 0..rows.len() {
        let row = rows[i];
        if !rows[..kept].iter().any(|&r| r & row == r) {
            rows[kept] = row;
            kept += 1;
        }
    }
    rows.truncate(kept);
}

struct Covers<'a> {
    prices: &'a [BigRational],
    rows: &'a [usize],
    fixed: BigRational,
    best: Option<BigInt>,
}

impl Covers<'_> {
    // Enumerate positive supports by deleting zero columns in increasing
    // order. Once a row hits just one column, no descendant can delete it.
    fn visit(&mut self, positive: usize, choices: usize) {
        let mut forced = 0;
        for &row in self.rows {
            let hit = row & positive;
            debug_assert_ne!(hit, 0);
            if hit.is_power_of_two() {
                forced |= hit;
            }
        }
        let mut free = 0;
        let mut arities = 0usize;
        let mut count = 0;
        for &row in self.rows {
            if row & forced == 0 {
                let hit = row & positive;
                free |= hit;
                arities |= 1 << hit.count_ones();
                count += 1;
            }
        }
        // Columns stranded behind forced ones cannot be positive at a
        // vertex. Delete them together, or stop if already fixed positive.
        if positive & !(free | forced | choices) != 0 {
            return;
        }
        if count >= free.count_ones() {
            let base = &self.fixed * product(self.prices, forced);
            if free == 0 {
                self.score(base, 1);
            } else if arities.is_power_of_two() {
                // For uniform residual rank k, every square nonsingular
                // tight system has solution 1/k throughout. Even if rank
                // deficient this is feasible. In particular pair ECs only
                // visit independent zero sets, never row combinations.
                let k = arities.trailing_zeros();
                self.score(base.pow(k as i32) * product(self.prices, free), k);
            } else {
                self.mixed(free, forced, &base);
            }
        }

        let mut remaining = free & choices;
        while remaining != 0 {
            let zero = 1 << remaining.trailing_zeros();
            remaining ^= zero;
            self.visit(forced | (free ^ zero), remaining);
        }
    }

    fn mixed(&mut self, free: usize, forced: usize, base: &BigRational) {
        let mut rows: Vec<_> = self
            .rows
            .iter()
            .filter(|&&r| r & forced == 0)
            .map(|&r| r & free)
            .collect();
        minimize(&mut rows);
        let n = free.count_ones() as usize;
        if rows.len() < n {
            return;
        }
        // A vertex needs n independent tight constraints on the free
        // columns. Mixed ranks can have denominators greater than two.
        combinations(&rows, n, &mut Vec::with_capacity(n), &mut |tight| {
            let Some((powers, degree)) = basis(tight, free) else {
                return;
            };
            if rows
                .iter()
                .any(|&r| bits(r).map(|i| powers[i]).sum::<i64>() < degree)
            {
                return;
            }
            let mut work = base.pow(degree as i32);
            for i in bits(free) {
                work *= self.prices[i].pow(powers[i] as i32);
            }
            self.score(work, degree as u32);
        });
    }

    fn score(&mut self, work: BigRational, degree: u32) {
        let value = ceil_root(work, degree);
        if self.best.as_ref().is_none_or(|best| value < *best) {
            self.best = Some(value);
        }
    }
}

fn combinations(
    rows: &[usize],
    need: usize,
    chosen: &mut Vec<usize>,
    visit: &mut impl FnMut(&[usize]),
) {
    if need == 0 {
        visit(chosen);
        return;
    }
    for i in 0..=rows.len() - need {
        chosen.push(rows[i]);
        combinations(&rows[i + 1..], need - 1, chosen, visit);
        chosen.pop();
    }
}

// Fraction-free Gauss-Jordan on [A | 1]. Each divided entry is a signed
// 0/1 minor of order d <= 18; the bordered Hadamard bound is
// (d+1)^((d+1)/2) / 2^d < 5_366_000. Even two products fit in i64,
// and the final determinant and Cramer numerators fit in i32.
fn basis(rows: &[usize], free: usize) -> Option<([i64; MAX_SITES], i64)> {
    const { assert!(MAX_SITES <= 18) };
    let n = rows.len();
    let mut matrix = [[0i64; MAX_SITES + 1]; MAX_SITES];
    for (a, &row) in matrix.iter_mut().zip(rows) {
        for (j, i) in bits(free).enumerate() {
            a[j] = ((row >> i) & 1) as i64;
        }
        a[n] = 1;
    }
    let mut det = 1;
    for j in 0..n {
        let pivot = (j..n).find(|&i| matrix[i][j] != 0)?;
        matrix.swap(j, pivot);
        let p = matrix[j];
        for (i, a) in matrix[..n].iter_mut().enumerate() {
            if i != j {
                for h in j + 1..=n {
                    a[h] = (p[j] * a[h] - a[j] * p[h]) / det;
                }
            }
        }
        det = p[j];
    }
    let mut powers = [0; MAX_SITES];
    let mut common = det.abs();
    for (i, a) in bits(free).zip(&matrix) {
        let p = a[n] * det.signum();
        if p <= 0 || p >= det.abs() {
            return None;
        }
        powers[i] = p;
        common = common.gcd(&p);
    }
    for i in bits(free) {
        powers[i] /= common;
    }
    Some((powers, det.abs() / common))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn price(n: u32) -> BigRational {
        BigRational::from_integer(n.into())
    }

    #[test]
    fn pins_are_paid_once_inside_the_joint_ceiling() {
        let prices = [
            BigRational::new(7.into(), 5.into()),
            price(2),
            price(2),
            price(2),
        ];
        // ceil(7/5 * sqrt(8)) = 4, not 5 from rounding sqrt(8) first.
        assert_eq!(tariff(&prices, &[15, 6, 1, 10, 12, 1, 10]), 4.into());
        assert_eq!(tariff(&prices, &[]), 1.into());
        assert_eq!(tariff(&prices, &[1, 1, 3]), 2.into());
    }

    #[test]
    fn weighted_zero_columns_can_beat_all_halves() {
        let prices = [price(2), price(3), price(101), price(1)];
        assert_eq!(tariff(&prices, &[3, 5, 6, 12]), 6.into());
        assert_eq!(tariff(&prices, &[7, 7, 15]), 2.into());
    }

    #[test]
    fn uniform_and_mixed_thirds() {
        assert_eq!(tariff(&vec![price(9); 4], &[7, 11, 13, 14]), 19.into());
        // Tight pair rows at the center plus one triple on the leaves:
        // x = (2,1,1,1)/3; 8^(5/3) = 32.
        assert_eq!(tariff(&vec![price(8); 4], &[3, 5, 9, 14]), 32.into());
    }

    #[test]
    fn odd_cycle_with_chords_uses_half_cover() {
        let mut rows: Vec<_> = (0..17).map(|i| (1 << i) | (1 << ((i + 1) % 17))).collect();
        rows.extend((0..11).map(|i| (1 << i) | (1 << (i + 3))));
        assert_eq!(tariff(&vec![price(4); 17], &rows), (1u32 << 17).into());
    }

    #[test]
    fn exact_square_and_tiny_rational_increment() {
        let r = BigInt::one() << 200usize;
        let mut prices = vec![BigRational::from_integer(r.clone()); 3];
        let exact = BigInt::one() << 300usize;
        assert_eq!(tariff(&prices, &[3, 5, 6]), exact);
        prices[0] += BigRational::new(BigInt::one(), r);
        assert_eq!(tariff(&prices, &[3, 5, 6]), exact + 1u8);
    }
}

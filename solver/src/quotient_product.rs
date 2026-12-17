//! Certified integer charge rows for the pendant-leaf quotient.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};

use super::model::{Mask, Rational};

const CHUNK_BITS: usize = 6;
const CHUNK_MASK: Mask = (1 << CHUNK_BITS) - 1;
const HIGH_BIT: u64 = 1 << 63;
// One connected charge contains at most one factor per vertex, leaving room for
// normalization carries when all input exponents are at the limit.
const INPUT_EXP_LIMIT: i32 = i32::MAX / (Mask::BITS as i32 + 1) - 2;

pub(crate) struct QuotientProduct<'a> {
    bases: &'a [Rational],
    parent: Vec<Mask>,
    directed: Vec<Option<&'a Rational>>,
    fast: Option<FastProducts>,
}

impl<'a> QuotientProduct<'a> {
    pub(crate) fn new(
        core: Mask,
        bases: &'a [Rational],
        parent: &[Mask],
        directed: &[Option<&'a Rational>],
    ) -> Self {
        let parent = &parent[..bases.len()];
        let directed = &directed[..bases.len()];
        Self {
            bases,
            parent: parent.to_vec(),
            directed: directed.to_vec(),
            fast: FastProducts::new(core, bases, parent, directed),
        }
    }

    /// `core` is connected. `leaves` contains the eligible pendants in exact ascending q order.
    /// `out[k]` is the capped, downward-rounded charge for the first k eligible leaves;
    /// its length must be one more than the leaf count. `floor` is already on the grid.
    pub(crate) fn charges(
        &self,
        core: Mask,
        leaves: impl Iterator<Item = usize> + Clone,
        exponent: i32,
        cap: u64,
        floor: u64,
        out: &mut [u64],
    ) {
        let grid = Grid {
            exponent,
            cap,
            floor,
        };
        let mut intervals = self.fast.as_ref().map(|fast| fast.core(core));
        let mut exact = None;
        let mut remaining = leaves.clone();
        let mut exact_count = 0;
        let mut charge = |count, interval: Option<Interval>| {
            interval
                .and_then(|interval| interval.grid(grid))
                .unwrap_or_else(|| {
                    let value = exact.get_or_insert_with(|| self.exact_core(core));
                    for v in remaining.by_ref().take(count - exact_count) {
                        exact_mul(value, self.directed[v].expect("pendant append factor"));
                    }
                    exact_count = count;
                    grid.exact(value)
                })
        };
        let mut quantized = if core.is_power_of_two() {
            None
        } else {
            Some(charge(0, intervals))
        };
        out[0] = quantized.unwrap_or(0);
        for (i, v) in leaves.enumerate() {
            let unchanged = match (&self.fast, &mut intervals) {
                (Some(fast), Some(raw)) => {
                    let q = fast.directed[v];
                    if q == Interval::ONE || *raw == Interval::ZERO {
                        true
                    } else {
                        *raw = raw.mul(q);
                        false
                    }
                }
                _ => false,
            };
            if !unchanged || quantized.is_none() {
                quantized = Some(charge(i + 1, intervals));
            }
            out[i + 1] = quantized.expect("initialized charge");
        }
    }

    fn exact_core(&self, core: Mask) -> Rational {
        let mut raw = Rational::one();
        for v in vertices(core) {
            let q = if self.parent[v] & core != 0 {
                self.directed[v].expect("core child append factor")
            } else {
                &self.bases[v]
            };
            exact_mul(&mut raw, q);
        }
        raw
    }
}

struct FastProducts {
    directed: Vec<Interval>,
    blocks: Vec<Block>,
}

impl FastProducts {
    fn new(
        core: Mask,
        bases: &[Rational],
        parent: &[Mask],
        directed: &[Option<&Rational>],
    ) -> Option<Self> {
        let directed = directed
            .iter()
            .map(|q| q.map_or(Some(Interval::ONE), Interval::encode))
            .collect::<Option<Vec<_>>>()?;
        let mut blocks = Vec::new();
        for shift in (0..bases.len()).step_by(CHUNK_BITS) {
            let available = ((core >> shift) & CHUNK_MASK) as usize;
            if available == 0 {
                continue;
            }
            let mut keys = [0; 1 << CHUNK_BITS];
            let mut with_top = [Interval::ONE; CHUNK_BITS];
            let mut ranks = [0; CHUNK_BITS];
            for i in vertices(available as Mask) {
                let v = shift + i;
                with_top[i] = Interval::encode(&bases[v])?;
                ranks[i] = depth(v, parent);
            }
            let mut entries = vec![Entry::EMPTY];
            for subset in 1..=available {
                if subset & !available != 0 {
                    continue;
                }
                let i = subset.trailing_zeros() as usize;
                let tail = entries[keys[subset & (subset - 1)] as usize];
                let q = directed[shift + i];
                let entry = if ranks[i] < tail.rank {
                    Entry {
                        rank: ranks[i],
                        all: tail.all.mul(q),
                        top: tail.all.mul(with_top[i]),
                    }
                } else {
                    Entry {
                        rank: tail.rank,
                        all: tail.all.mul(q),
                        top: tail.top.mul(q),
                    }
                };
                keys[subset] = entries.len() as u8;
                entries.push(entry);
            }
            blocks.push(Block {
                shift,
                keys,
                entries: entries.into_boxed_slice(),
            });
        }
        Some(Self { directed, blocks })
    }

    fn core(&self, mask: Mask) -> Interval {
        let mut result = Interval::ONE;
        let mut pending = &Entry::EMPTY;
        for block in &self.blocks {
            let subset = ((mask >> block.shift) & CHUNK_MASK) as usize;
            if subset == 0 {
                continue;
            }
            let entry = &block.entries[block.keys[subset] as usize];
            // Only the shallowest vertex uses its base, not its parent append factor.
            let factor = if entry.rank < pending.rank {
                std::mem::replace(&mut pending, entry).all
            } else {
                entry.all
            };
            result = result.mul(factor);
        }
        result.mul(pending.top)
    }
}

struct Block {
    shift: usize,
    keys: [u8; 1 << CHUNK_BITS],
    entries: Box<[Entry]>,
}

#[derive(Clone, Copy)]
struct Entry {
    rank: u8,
    all: Interval,
    top: Interval,
}

impl Entry {
    const EMPTY: Self = Self {
        rank: u8::MAX,
        all: Interval::ONE,
        top: Interval::ONE,
    };
}

fn depth(mut v: usize, parent: &[Mask]) -> u8 {
    let mut depth = 0;
    while parent[v] != 0 {
        v = parent[v].trailing_zeros() as usize;
        depth += 1;
    }
    depth
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Interval {
    lo: u64,
    hi: u64,
    lo_exp: i32,
    hi_exp: i32,
}

impl Interval {
    const ZERO: Self = Self {
        lo: 0,
        hi: 0,
        lo_exp: 0,
        hi_exp: 0,
    };
    const ONE: Self = Self {
        lo: HIGH_BIT,
        hi: HIGH_BIT,
        lo_exp: 0,
        hi_exp: 0,
    };

    fn encode(raw: &Rational) -> Option<Self> {
        let n = &raw.numerator;
        let d = &raw.denominator;
        if n.is_zero() {
            return Some(Self::ZERO);
        }
        if n == d {
            return Some(Self::ONE);
        }
        let mut exp = i32::try_from(i128::from(n.bits()) - i128::from(d.bits())).ok()?;
        if exp.unsigned_abs() > INPUT_EXP_LIMIT as u32 {
            return None;
        }
        let lower_than_power = if exp >= 0 {
            n < &(d << exp as usize)
        } else {
            &(n << exp.unsigned_abs() as usize) < d
        };
        if lower_than_power {
            exp -= 1;
        }
        let shift = 63 - exp;
        let (q, r) = if shift >= 0 {
            (n << shift as usize).div_rem(d)
        } else {
            n.div_rem(&(d << shift.unsigned_abs() as usize))
        };
        let lo = q.to_u64().expect("normalized significand");
        let hi = lo.checked_add(if r.is_zero() { 0 } else { 1 });
        let (hi, hi_exp) = hi.map_or((HIGH_BIT, exp + 1), |hi| (hi, exp));
        Some(Self {
            lo,
            hi,
            lo_exp: exp,
            hi_exp,
        })
    }

    #[inline]
    fn mul(self, other: Self) -> Self {
        if other == Self::ONE {
            return self;
        }
        if self == Self::ONE {
            return other;
        }
        if self == Self::ZERO || other == Self::ZERO {
            return Self::ZERO;
        }
        let low = u128::from(self.lo) * u128::from(other.lo);
        let high = u128::from(self.hi) * u128::from(other.hi);
        let lo_shift = 63 + (low >> 127) as u32;
        let hi_shift = 63 + (high >> 127) as u32;
        let lo = (low >> lo_shift) as u64;
        // Even (u64::MAX)^2 leaves more than 2^64 spare before u128::MAX.
        let upper = (high + ((1u128 << hi_shift) - 1)) >> hi_shift;
        let hi_exp = self.hi_exp + other.hi_exp + (hi_shift - 63) as i32;
        let (hi, hi_exp) = if upper > u128::from(u64::MAX) {
            (HIGH_BIT, hi_exp + 1)
        } else {
            (upper as u64, hi_exp)
        };
        Self {
            lo,
            hi,
            lo_exp: self.lo_exp + other.lo_exp + (lo_shift - 63) as i32,
            hi_exp,
        }
    }

    #[inline]
    fn grid(self, grid: Grid) -> Option<u64> {
        let lo = grid.endpoint(self.lo, self.lo_exp);
        let hi = grid.endpoint(self.hi, self.hi_exp);
        (lo == hi).then_some(lo)
    }
}

#[derive(Clone, Copy)]
struct Grid {
    exponent: i32,
    cap: u64,
    floor: u64,
}

impl Grid {
    #[inline]
    fn endpoint(self, sig: u64, exp: i32) -> u64 {
        let exp = i64::from(exp) + i64::from(self.exponent);
        let raw = if sig == 0 || exp < 0 {
            0
        } else if exp > 63 {
            self.cap
        } else {
            (sig >> (63 - exp)).min(self.cap)
        };
        raw.max(self.floor)
    }

    fn exact(self, value: &Rational) -> u64 {
        let (n, d) = (&value.numerator, &value.denominator);
        let scaled: BigUint = if self.exponent >= 0 {
            (n << self.exponent as usize) / d
        } else {
            n / (d << self.exponent.unsigned_abs() as usize)
        };
        scaled
            .to_u64()
            .unwrap_or(self.cap)
            .min(self.cap)
            .max(self.floor)
    }
}

fn exact_mul(value: &mut Rational, q: &Rational) {
    if q.numerator != q.denominator && !value.numerator.is_zero() {
        value.numerator *= &q.numerator;
        value.denominator *= &q.denominator;
    }
}

fn vertices(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let v = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(v)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ambiguous_integer_boundary_replays_the_exact_rational() {
        let d = BigUint::from(1u8) << 96usize;
        let q = Rational::new(&d - 1u8, d).unwrap();
        let bases = [Rational::one(), Rational::one()];
        let product = QuotientProduct::new(0b11, &bases, &[0, 1], &[None, Some(&q)]);
        let grid = Grid {
            exponent: 0,
            cap: 10,
            floor: 0,
        };
        assert_eq!(product.fast.as_ref().unwrap().core(0b11).grid(grid), None);
        let mut out = [10];
        product.charges(0b11, std::iter::empty(), 0, 10, 0, &mut out);
        assert_eq!(out, [0]);
        product.charges(0b11, std::iter::empty(), 0, 10, 1, &mut out);
        assert_eq!(out, [1]);
    }

    #[test]
    fn sparse_core_uses_the_shallowest_base_and_applies_floor_after_each_prefix() {
        let high = Mask::BITS as usize - 1;
        let top_bit: Mask = 1 << high;
        let middle_bit: Mask = 1 << 7;
        let one = Rational::one();
        let zero = Rational::zero();
        let tiny = Rational::parse("1e-80").unwrap();
        let huge = Rational::parse("1e80").unwrap();
        let mut bases = vec![one.clone(); high + 1];
        let mut parent = vec![0; high + 1];
        let mut q = vec![None; high + 1];
        bases[high] = huge.clone();
        parent[high] = 1 << 1;
        parent[7] = top_bit;
        parent[2] = top_bit;
        parent[8] = middle_bit;
        parent[9] = middle_bit;
        q[high] = Some(&zero);
        q[7] = Some(&tiny);
        q[2] = Some(&tiny);
        q[8] = Some(&one);
        q[9] = Some(&huge);
        let full = (1 << 1) | top_bit | middle_bit;
        let core = top_bit | middle_bit;
        let product = QuotientProduct::new(full, &bases, &parent, &q);
        let mut out = [0; 4];
        product.charges(core, [2, 8, 9].into_iter(), 4, u64::MAX, 3, &mut out);
        assert_eq!(out, [16, 3, 3, 16]);
        product.charges(full, [2, 8, 9].into_iter(), 4, u64::MAX, 3, &mut out);
        assert_eq!(out, [3, 3, 3, 3]);
        product.charges(full, [2, 8, 9].into_iter(), 4, u64::MAX, 0, &mut out);
        assert_eq!(out, [0; 4]);
        product.charges(top_bit, [2].into_iter(), 4, 10, 3, &mut out[..2]);
        assert_eq!(&out[..2], &[0, 10]);
    }

    #[test]
    fn certified_prefix_floors_match_direct_biguint_quantization() {
        let mut seed = 41u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) % 7001 + 1
        };
        let mut certified = 0;
        for _ in 0..96 {
            let mut raw = Rational::one();
            let mut interval = Interval::ONE;
            for _ in 0..12 {
                let factor = Rational::new(next().into(), next().into()).unwrap();
                raw.numerator *= &factor.numerator;
                raw.denominator *= &factor.denominator;
                interval = interval.mul(Interval::encode(&factor).unwrap());
                for exponent in [-24, -2, 0, 7, 42, 63] {
                    let grid = Grid {
                        exponent,
                        cap: (1 << 54) - 1,
                        floor: 0,
                    };
                    if let Some(value) = interval.grid(grid) {
                        assert_eq!(value, grid.exact(&raw));
                        certified += 1;
                    }
                }
            }
        }
        assert!(certified > 6_000);
    }
}

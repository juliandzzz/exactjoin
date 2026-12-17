import JoinOrder.StrongHardnessComplete

/-! # Exact sizes and prime support of exponential tree primitives -/

namespace JoinOrder.TreeClsHard

open StrongHardnessComplete

/-- Both parts of the reduced fraction are supported on the primes 2 and 3. -/
def smooth23 (x : ℚ) : Prop :=
  ∃ i j : ℕ, x.num.natAbs ∣ 2 ^ i * 3 ^ j ∧ x.den ∣ 2 ^ i * 3 ^ j

/-- Each part divides a power of `p * q` of exponent at most `3 * N + 1`. -/
def bitBudget (N : ℕ) := ((16 * N + 2) * 2) * (3 * N + 1)

private def PartsDvd (m : ℕ) (x : ℚ) : Prop := x.num.natAbs ∣ m ∧ x.den ∣ m

private theorem partsDvd_div {m a b : ℕ} (hm : 0 < m) (ha : a ∣ m) (hb : b ∣ m) :
    PartsDvd m ((a : ℚ) / b) := by
  have hb₀ : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hb hm).ne'
  rw [← Int.cast_natCast, ← Int.cast_natCast b, ← Rat.divInt_eq_div]
  constructor
  · have hd := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (a : ℤ) hb₀)
    rw [Int.natAbs_natCast] at hd
    exact hd.trans ha
  · exact (Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)).trans hb

/-- Taking the reciprocal for negative exponents exchanges two divisors of the same
number, so the common bound only depends on the absolute exponent. -/
private theorem partsDvd_powers {m p q r s : ℕ} (hm : 0 < m)
    (hp : p ∣ m) (hq : q ∣ m) (hr : r ∣ m) (hs : s ∣ m) (e : ℤ) (k : ℕ) :
    PartsDvd (m ^ (e.natAbs + k)) (((p : ℚ) / q) ^ e * ((r : ℚ) / s) ^ k) := by
  obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y : ℕ, x ∣ m ∧ y ∣ m ∧
      ((p : ℚ) / q) ^ e = ((x : ℚ) / y) ^ e.natAbs := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
    · exact ⟨p, q, hp, hq, by simp⟩
    · exact ⟨q, p, hq, hp, by rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div,
        Int.natAbs_neg, Int.natAbs_natCast]⟩
  have hn := mul_dvd_mul (pow_dvd_pow_of_dvd hx e.natAbs) (pow_dvd_pow_of_dvd hr k)
  have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hy e.natAbs) (pow_dvd_pow_of_dvd hs k)
  rw [hxy, div_pow, div_pow, div_mul_div_comm, pow_add]
  simpa only [Nat.cast_mul, Nat.cast_pow] using partsDvd_div (by positivity) hn hd

private theorem primitive_divisors (p q k a : ℕ) (e : ℤ) (hp : 0 < p) (hq : 0 < q) :
    PartsDvd ((p * q) ^ (a + k)) ((q : ℚ) ^ k * ((p : ℚ) / q) ^ a) ∧
    PartsDvd ((p * q) ^ (e.natAbs + k)) (((p : ℚ) / q) ^ e / (q : ℚ) ^ k) := by
  have hm := Nat.mul_pos hp hq
  have h₁ := dvd_mul_right p q
  have h₂ := dvd_mul_left q p
  constructor
  · rw [mul_comm ((q : ℚ) ^ k)]
    simpa using partsDvd_powers hm h₁ h₂ h₂ (one_dvd _) a k
  · simpa [div_eq_mul_inv] using partsDvd_powers hm h₁ h₂ (one_dvd _) h₂ e k

private theorem parts_small {N p q e : ℕ} {x : ℚ} (hq : 0 < q) (hqp : q < p)
    (hb : p ≤ 2 ^ (16 * N + 2)) (he : e ≤ 3 * N + 1)
    (h : PartsDvd ((p * q) ^ e) x) : Small (2 ^ bitBudget N) x := by
  have hm : 0 < (p * q) ^ e := pow_pos (Nat.mul_pos (hq.trans hqp) hq) _
  have hsize : (p * q) ^ e ≤ 2 ^ bitBudget N := by
    unfold bitBudget
    rw [pow_mul, pow_mul, sq]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul hb (hqp.le.trans hb)) _).trans
      (Nat.pow_le_pow_right (by positivity) he)
  exact ⟨(Nat.le_of_dvd hm h.1).trans hsize, (Nat.le_of_dvd hm h.2).trans hsize⟩

/-- The factor `q ^ (Z + 1)` clears all base denominators and bounds the numerator
of the selectivity before division. Size bounds use the reduced fractions. -/
theorem primitive_bounds (N p q Z a : ℕ) (w : ℤ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hl : 1 < (p : ℚ) / q) (hu : (p : ℚ) / q ≤ 2) (hb : p ≤ 2 ^ (16 * N + 2))
    (hZ : Z ≤ N) (ha : a ≤ Z) (hw : w.natAbs ≤ Z) :
    (∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 ^ bitBudget N ∧
        (b : ℚ) = (q : ℚ) ^ (Z + 1) * ((p : ℚ) / q) ^ a) ∧
    (0 < ((p : ℚ) / q) ^ (w - (a : ℤ)) / (q : ℚ) ^ (Z + 1) ∧
      ((p : ℚ) / q) ^ (w - (a : ℤ)) / (q : ℚ) ^ (Z + 1) ≤ 1 ∧
      Small (2 ^ bitBudget N) (((p : ℚ) / q) ^ (w - (a : ℤ)) / (q : ℚ) ^ (Z + 1))) := by
  have hq₀ : 0 < q := by omega
  have hqℚ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hqp : q < p := by
    have h := (lt_div_iff₀ (by positivity : 0 < (q : ℚ))).mp hl
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨hbases, hfactors⟩ := primitive_divisors p q (Z + 1) a (w - a) hp hq₀
  constructor
  · have hbase : ((q ^ (Z + 1 - a) * p ^ a : ℕ) : ℚ) =
        (q : ℚ) ^ (Z + 1) * ((p : ℚ) / q) ^ a := by
      have hpow : (q : ℚ) ^ (Z + 1) = (q : ℚ) ^ (Z + 1 - a) * (q : ℚ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : a ≤ Z + 1)]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hpow, div_pow, mul_assoc,
        mul_div_cancel₀ _ (by positivity)]
    refine ⟨_, Nat.mul_pos (pow_pos hq₀ _) (pow_pos hp _), ?_, hbase⟩
    rw [← hbase] at hbases
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using
      (parts_small hq₀ hqp hb (by omega) hbases).1
  · refine ⟨div_pos (zpow_pos (lt_trans zero_lt_one hl) _) (by positivity),
      (div_le_one₀ (by positivity)).mpr ?_,
      parts_small hq₀ hqp hb (by omega) hfactors⟩
    calc
      _ ≤ ((p : ℚ) / q) ^ ((Z + 1 : ℕ) : ℤ) := zpow_le_zpow_right₀ hl.le (by omega)
      _ = ((p : ℚ) / q) ^ (Z + 1) := zpow_natCast _ _
      _ ≤ (q : ℚ) ^ (Z + 1) := pow_le_pow_left₀ (by positivity) (hu.trans hqℚ) _

/-- Fixed-prime support survives reduction to lowest terms, even without any size
or sign restriction on the exponent. -/
theorem primitive_smooth (p q Z a : ℕ) (w : ℤ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hs : ∃ i j : ℕ, (p = 2 ^ i ∧ q = 3 ^ j) ∨ (p = 3 ^ j ∧ q = 2 ^ i)) :
    smooth23 ((q : ℚ) ^ (Z + 1) * ((p : ℚ) / q) ^ a) ∧
    smooth23 (((p : ℚ) / q) ^ (w - (a : ℤ)) / (q : ℚ) ^ (Z + 1)) := by
  obtain ⟨i, j, h⟩ := hs
  have hpq : p * q = 2 ^ i * 3 ^ j := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  have smooth {x : ℚ} {n : ℕ} (hx : PartsDvd ((p * q) ^ n) x) : smooth23 x := by
    rw [hpq, mul_pow, ← pow_mul, ← pow_mul] at hx
    exact ⟨i * n, j * n, hx⟩
  exact (primitive_divisors p q (Z + 1) a (w - a) hp (by omega)).imp smooth smooth

end JoinOrder.TreeClsHard

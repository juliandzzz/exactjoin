import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semifield

/-!
The polynomial-range construction, §B2: dyadic rational centers, unary amplification
and a finite deterministic cost budget. No probabilistic statement is used here.
-/

namespace JoinOrder.FixedSmoothedRange

open Finset

/-- The integer implementation of the binary log scale. -/
def scale (a N : ℕ) : ℕ := Nat.log 2 N / a

theorem scale_eq_floor (a N : ℕ) :
    scale a N = ⌊Real.logb 2 N / a⌋₊ := by
  rw [Nat.floor_div_natCast]
  simpa [scale] using congrArg (· / a) (Real.natFloor_logb_natCast 2 N).symm

/-- A fixed denominator works for every input size, however small the range exponent. -/
theorem exists_scale_parameter {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, 0 < a ∧ 4 / c < a := by
  obtain ⟨a, ha⟩ := exists_nat_gt (4 / c)
  exact ⟨a, by exact_mod_cast (show (0 : ℝ) < a from lt_trans (by positivity) ha), ha⟩

/-- Both vertex and edge centers use a signed integer exponent. -/
def center (ℓ : ℕ) (k : ℤ) : ℚ := 2 ^ ((ℓ : ℤ) * k)

theorem center_cast (ℓ : ℕ) (k : ℤ) :
    (center ℓ k : ℝ) = (2 : ℝ) ^ ((ℓ : ℝ) * k) := by
  rw [center, Rat.cast_zpow, Rat.cast_ofNat, ← Real.rpow_intCast]
  push_cast
  rfl

theorem center_strict {c : ℝ} {a N : ℕ} (hc : 0 < c) (ha : 4 / c < a)
    (hN : 1 < N) {k : ℤ} (hk : -4 ≤ k ∧ k ≤ 4) :
    (center (scale a N) k : ℝ) ∈ Set.Ioo ((N : ℝ) ^ (-c)) ((N : ℝ) ^ c) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have ha' : (0 : ℝ) < a := lt_trans (by positivity) ha
  have hlog := Real.logb_pos (b := 2) (by norm_num) hN'
  have hscale : (scale a N : ℝ) * a ≤ Real.logb 2 N := by
    rw [scale_eq_floor]
    exact (le_div_iff₀ ha').mp (Nat.floor_le (by positivity))
  have hgap : (scale a N : ℝ) * 4 < Real.logb 2 N * c := by
    calc
      _ ≤ Real.logb 2 N * (4 / a) := by
        rw [← mul_div_assoc, le_div_iff₀ ha']
        linarith
      _ < _ := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha').mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ hc).mp ha)) hlog
  have castK : -(4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have repr (x : ℝ) : (N : ℝ) ^ x = (2 : ℝ) ^ (Real.logb 2 N * x) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [center_cast, repr, repr c, Set.mem_Ioo]
  constructor
  · apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith [mul_le_mul_of_nonneg_left castK.1 (Nat.cast_nonneg (α := ℝ) (scale a N))]
  · apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left castK.2 (by positivity)) hgap

/-- The shifted coefficients for the spider, with strict bounds even at the endpoints. -/
theorem shifted_centers_strict {c : ℝ} {a N : ℕ} (hc : 0 < c) (ha : 4 / c < a)
    (hN : 1 < N) {α β : ℤ} (hv : 0 ≤ α ∧ α ≤ 2) (he : -3 ≤ β ∧ β ≤ 0) :
    (center (scale a N) (α + 1) : ℝ) ∈ Set.Ioo ((N : ℝ) ^ (-c)) ((N : ℝ) ^ c) ∧
    (center (scale a N) (β - 1) : ℝ) ∈ Set.Ioo ((N : ℝ) ^ (-c)) ((N : ℝ) ^ c) :=
  ⟨center_strict hc ha hN (by omega), center_strict hc ha hN (by omega)⟩

def repetitions (a m : ℕ) : ℕ := 8 * m ^ (8 * a + 4)

theorem repetitions_spec (a m : ℕ) :
    8 ∣ repetitions a m ∧ 8 * m ≤ repetitions a m := by
  refine ⟨dvd_mul_right _ _, Nat.mul_le_mul_left 8 ?_⟩
  exact Nat.le_self_pow (by omega) m

/-- Vertex count including the buffer arm, for a unary expansion of length `R`. -/
def bufferedSize (m r R : ℕ) : ℕ :=
  1 + (m * (70 * m - 12 * r + 15) + 2 * r + 5 * m) * R + R / 4

theorem bufferedSize_bounds {m r R : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) (hR : 1 ≤ R) :
    R ≤ bufferedSize m r R ∧ bufferedSize m r R ≤ 94 * m ^ 2 * R := by
  let d := m * (70 * m - 12 * r + 15) + 2 * r + 5 * m
  have dpos : 1 ≤ d := by unfold d; omega
  have dub : d ≤ 92 * m ^ 2 := by
    have h := Nat.mul_le_mul_left m (show 70 * m - 12 * r + 15 ≤ 85 * m by omega)
    unfold d
    nlinarith [Nat.mul_le_mul_left m hm]
  have h : R ≤ m ^ 2 * R := Nat.le_mul_of_pos_left R (by positivity)
  change R ≤ 1 + d * R + R / 4 ∧ 1 + d * R + R / 4 ≤ _
  constructor
  · exact (Nat.le_mul_of_pos_left R dpos).trans (by omega)
  · nlinarith [Nat.mul_le_mul_right R dub, Nat.div_le_self R 4]

/-- Ratio for the early bank/buffer charges, and per-charge bound everywhere else. -/
noncomputable def ratio (ℓ : ℕ) : ℝ := (2 : ℝ) ^ (-(7 * (ℓ : ℝ) / 10))

noncomputable def tailPrice (ℓ R : ℕ) : ℝ := (2 : ℝ) ^ (-(7 * (ℓ : ℝ) * R / 64))

noncomputable def budget (ℓ R m N : ℕ) : ℝ :=
  ((m : ℝ) + 1) * (ratio ℓ / (1 - ratio ℓ)) + N * tailPrice ℓ R

theorem geometric_budget {ℓ : ℕ} (hℓ : 0 < ℓ) (R m N : ℕ) :
    ((m : ℝ) + 1) * (∑ k ∈ Ico 1 N, ratio ℓ ^ k) + N * tailPrice ℓ R ≤
      budget ℓ R m N := by
  have hq : ratio ℓ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    apply neg_neg_of_pos; positivity)
  have hq0 : 0 ≤ ratio ℓ := by unfold ratio; positivity
  unfold budget
  gcongr
  simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := N) hq0 hq

private theorem scale_growth {a m N : ℕ} (ha : 0 < a) (hm : 4 ≤ m)
    (hN : repetitions a m ≤ N) :
    m ^ 4 ≤ 2 ^ scale a N ∧ N < 2 ^ (a * (scale a N + 1)) := by
  have upper : N < 2 ^ (a * (scale a N + 1)) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ _ ha)
  have hpow : (m ^ 8) ^ a < (2 ^ (scale a N + 1)) ^ a := by
    rw [← pow_mul, ← pow_mul, mul_comm (scale a N + 1)]
    refine lt_of_le_of_lt (le_trans ?_ hN) upper
    exact (Nat.pow_le_pow_right (by omega) (by omega : 8 * a ≤ 8 * a + 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
  have h : m ^ 8 < 2 ^ (scale a N + 1) := (Nat.pow_lt_pow_iff_left ha.ne').mp hpow
  rw [pow_succ 2 (scale a N)] at h
  have h4 : 2 ≤ m ^ 4 := le_trans (by omega) (Nat.le_self_pow (by decide) m)
  have h8 : 2 * m ^ 4 ≤ m ^ 8 := by
    rw [show 8 = 4 + 4 by decide, pow_add]
    exact Nat.mul_le_mul_right _ h4
  exact ⟨by omega, upper⟩

private theorem ratio_bound {ℓ m : ℕ} (hm : 4 ≤ m) (hg : m ^ 4 ≤ 2 ^ ℓ) :
    ratio ℓ ≤ 1 / (m : ℝ) ^ 2 := by
  have h : (m : ℝ) ^ 4 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hg
  have hs : ((m : ℝ) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ (7 * (ℓ : ℝ) / 10)) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    refine h.trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  rw [ratio, Real.rpow_neg (by norm_num), one_div]
  exact inv_anti₀ (by positivity) (le_of_sq_le_sq hs (by positivity))

private theorem tail_bound {ℓ R a N : ℕ} (hℓ : 0 < ℓ) (hR : 64 * a ≤ R)
    (hn : 0 < N) (hu : N < 2 ^ (a * (ℓ + 1))) :
    (N : ℝ) * tailPrice ℓ R ≤ 1 / (N : ℝ) := by
  have h : (N : ℝ) ≤ (2 : ℝ) ^ (a * (ℓ + 1)) := by exact_mod_cast hu.le
  have hs : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (7 * (ℓ : ℝ) * R / 64) := by
    refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr : 64 * (a : ℝ) ≤ R := by exact_mod_cast hR
    have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) ℓ),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) a), Nat.cast_nonneg (α := ℝ) a]
  rw [tailPrice, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa [sq] using hs

/-- An explicit finite threshold, not an asymptotic or probabilistic premise.
Only the lower bound on the number of vertices is needed. -/
theorem amplified_budget {a m N : ℕ} (ha : 0 < a) (ham : 8 * a ≤ m)
    (hN : repetitions a m ≤ N) :
    0 < scale a N ∧ budget (scale a N) (repetitions a m) m N < 1 := by
  have hm : 4 ≤ m := by omega
  obtain ⟨hg, hu⟩ := scale_growth ha hm hN
  have hℓ : 0 < scale a N := Nat.pos_of_ne_zero fun hz => by
    rw [hz, pow_zero] at hg
    have := Nat.le_self_pow (by decide : 4 ≠ 0) m
    omega
  have hR := (repetitions_spec a m).2
  have ht := tail_bound hℓ (show 64 * a ≤ repetitions a m by omega) (by omega) hu
  have hq := ratio_bound hm hg
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have hq' : ratio (scale a N) < 1 := by
    refine lt_of_le_of_lt hq ((div_lt_iff₀ (by positivity)).mpr ?_)
    nlinarith
  have early : ((m : ℝ) + 1) * (ratio (scale a N) / (1 - ratio (scale a N))) ≤ 1 / 3 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3 * (m : ℝ) + 4)
    rw [← mul_div_assoc, mul_one] at h
    have hbound : (3 * (m : ℝ) + 4) / (m : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have late := ht.trans (one_div_le_one_div_of_le (by norm_num) hn')
  exact ⟨hℓ, by unfold budget; linarith⟩

/-- Once amplified, all bases exceed one and all edge factors are strictly
selective, in addition to lying strictly inside the prescribed magnitude range. -/
theorem amplified_centers {a m N : ℕ} {c : ℝ} (hc : 0 < c) (hca : 4 / c < a)
    (ham : 8 * a ≤ m) (hN : repetitions a m ≤ N)
    {α β : ℤ} (hv : 0 ≤ α ∧ α ≤ 2) (he : -3 ≤ β ∧ β ≤ 0) :
    (center (scale a N) (α + 1) : ℝ) ∈ Set.Ioo 1 ((N : ℝ) ^ c) ∧
    (center (scale a N) (β - 1) : ℝ) ∈ Set.Ioo ((N : ℝ) ^ (-c)) 1 := by
  have ha : 0 < a := by exact_mod_cast (show (0 : ℝ) < a from lt_trans (by positivity) hca)
  have hℓ := (amplified_budget ha ham hN).1
  have hn : 1 < N := by have := (repetitions_spec a m).2; omega
  obtain ⟨hb, hf⟩ := shifted_centers_strict hc hca hn hv he
  refine ⟨⟨?_, hb.2⟩, ⟨hf.1, ?_⟩⟩
  · rw [center_cast]
    exact Real.one_lt_rpow (by norm_num)
      (mul_pos (by positivity) (Int.cast_pos.mpr (by omega)))
  · rw [center_cast]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.mpr (by omega)))

end JoinOrder.FixedSmoothedRange

module

public import Mathlib.Data.Int.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Dyadic downward rounding and its rational error budget

The exponent is the integer base-two logarithm. A short inductive estimate on powers
avoids real logarithms or exponentials in the final relative error bound.
-/

namespace JoinOrder.TreeClsMT.FPTAS

def K₀ (c N : ℕ) (ε : ℚ) : ℕ := ⌈4 * ((c : ℚ) + 1) * N / ε⌉₊

def α (K : ℕ) : ℚ := 1 + 1 / (K : ℚ)

def dyadic (x : ℚ) : ℚ := (2 : ℚ) ^ Int.log 2 x

def mantissa (K : ℕ) (x : ℚ) : ℕ := ⌊(K : ℚ) * x / dyadic x⌋₊

def R (K : ℕ) (x : ℚ) : ℚ := dyadic x * mantissa K x / K

variable {K c N : ℕ} {x ε : ℚ}

theorem one_le_α (K : ℕ) : 1 ≤ α K := by
  exact le_add_of_nonneg_right (by positivity)

theorem dyadic_pos (x : ℚ) : 0 < dyadic x := by
  exact zpow_pos (by norm_num : (0 : ℚ) < 2) _

theorem dyadic_bounds (hx : 0 < x) :
    dyadic x ≤ x ∧ x < (2 : ℚ) ^ (Int.log 2 x + 1) := by
  constructor
  · simpa [dyadic] using Int.zpow_log_le_self (by decide : 1 < 2) hx
  · simpa using Int.lt_zpow_succ_log_self (by decide : 1 < 2) x

/-- There are at most `K` choices of the integer mantissa in each dyadic interval. -/
theorem mantissa_bounds (hK : 0 < K) (hx : 0 < x) :
    K ≤ mantissa K x ∧ mantissa K x < 2 * K := by
  have hk : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hd := dyadic_pos x
  obtain ⟨hl, hu⟩ := dyadic_bounds hx
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at hu
  constructor
  · exact Nat.le_floor ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hl hk.le))
  · apply (Nat.floor_lt (div_nonneg (mul_nonneg hk.le hx.le) hd.le)).mpr
    rw [div_lt_iff₀ hd, Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_lt_mul_of_pos_left hu hk).trans_eq (by unfold dyadic; ring)

/-- Downward rounding, with one relative error factor per port. -/
theorem R_bounds (hK : 0 < K) (hx : 0 < x) :
    0 < R K x ∧ R K x ≤ x ∧ x ≤ α K * R K x := by
  have hk : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  have hd := dyadic_pos x
  have hm : (K : ℚ) ≤ mantissa K x := Nat.cast_le.mpr (mantissa_bounds hK hx).1
  have hmpos := hk.trans_le hm
  have hlo : (mantissa K x : ℚ) ≤ K * x / dyadic x :=
    Nat.floor_le (div_nonneg (mul_nonneg hk.le hx.le) hd.le)
  have hhi : (K : ℚ) * x / dyadic x < mantissa K x + 1 := Nat.lt_floor_add_one _
  unfold R
  refine ⟨div_pos (mul_pos hd hmpos) hk, (div_le_iff₀ hk).mpr ?_, ?_⟩
  · rw [mul_comm, mul_comm x]
    exact (le_div_iff₀ hd).mp hlo
  · have hm1 : (mantissa K x : ℚ) + 1 ≤ α K * mantissa K x := by
      rw [α, add_mul, one_mul, one_div, inv_mul_eq_div]
      exact add_le_add_right ((one_le_div hk).mpr hm) _
    rw [← mul_div_assoc, le_div_iff₀ hk, mul_comm x]
    exact ((div_lt_iff₀ hd).mp (hhi.trans_le hm1)).le.trans_eq (by ring)

theorem K₀_pos (hN : 0 < N) (hε : 0 < ε) : 0 < K₀ c N ε :=
  Nat.ceil_pos.mpr (by positivity)

/-- Up to total step size 1/2, each successive power is at most 2, so the increment
is at most twice the step size. -/
private theorem pow_bound {δ : ℚ} (hδ : 0 ≤ δ) (n : ℕ) (h : 2 * n * δ ≤ 1) :
    (1 + δ) ^ n ≤ 1 + 2 * n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hn : 2 * (n : ℚ) * δ ≤ 1 := by linarith
    have hn2 : (1 + δ) ^ n ≤ 2 := (ih hn).trans (by linarith)
    rw [pow_succ, mul_add, mul_one]
    exact (add_le_add (ih hn) (mul_le_mul_of_nonneg_right hn2 hδ)).trans_eq (by ring)

/-- The full budget of `2(c+1)N` factors is already within `1+ε` over the rationals. -/
theorem α_pow_le (hN : 0 < N) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    α (K₀ c N ε) ^ (2 * (c + 1) * N) ≤ 1 + ε := by
  have hk : (0 : ℚ) < K₀ c N ε := Nat.cast_pos.mpr (K₀_pos hN hε)
  have hkε : 4 * ((c : ℚ) + 1) * N ≤ K₀ c N ε * ε :=
    (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hstep : 2 * ((2 * (c + 1) * N : ℕ) : ℚ) * (1 / K₀ c N ε) ≤ ε := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hk, mul_comm ε]
    push_cast
    exact le_trans (le_of_eq (by ring)) hkε
  exact (pow_bound (by positivity) _ (hstep.trans hε1)).trans (add_le_add_right hstep 1)

end JoinOrder.TreeClsMT.FPTAS

import JoinOrderNext.TTNSpiderGapBase
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# The Subset Sum gap for the three-group spider objective

The error estimates use only finite rational arithmetic. In the symmetric sum of
the two split products, inserting an arm of mass `x` updates the quadratic
remainder by `x` times a first-order remainder. This avoids an expansion into
elementary symmetric polynomials. The tip charges then cancel the diagonal and
the unwanted linear term, leaving a separated square of an integer difference.
-/

namespace JoinOrder.TTN.Spider

open Finset

variable {I : Type*} [Fintype I] {u c suffix : I → ℚ} {A : Finset I}

/-- The symmetric product retains the cross terms; the diagonal is subtracted. -/
private theorem second_order_products (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000)
    (A : Finset I) :
    let s := ∑ i ∈ A, u i
    let X := ∏ i ∈ A, (1 + u i)
    let R := ∏ i ∈ A, (1 - u i)
    |X + R - 2 - (s ^ 2 - ∑ i ∈ A, u i ^ 2)| ≤ s ^ 3 := by
  classical
  induction A using Finset.induction_on with
  | empty => norm_num
  | @insert i A hi ih =>
    dsimp only at ih ⊢
    rw [sum_insert hi, sum_insert hi, prod_insert hi, prod_insert hi]
    obtain ⟨hX, hX', hR, hR'⟩ := first_order_products hu ht A
    let s := ∑ j ∈ A, u j
    let X := ∏ j ∈ A, (1 + u j)
    let R := ∏ j ∈ A, (1 - u j)
    have lo : -(s ^ 2) ≤ X - R - 2 * s := by linarith only [hX, hR']
    have hi' : X - R - 2 * s ≤ s ^ 2 := by linarith only [hX', hR]
    have hs : 0 ≤ s := (mass_bounds hu A).1
    have hstep : s ^ 3 + u i * s ^ 2 ≤ (u i + s) ^ 3 := by
      linarith only [mul_nonneg (hu i) (sq_nonneg s), mul_nonneg (sq_nonneg (u i)) hs,
        pow_nonneg (hu i) 3]
    rw [abs_le] at ih ⊢
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_left lo (hu i), hstep]
    · linarith only [ih.2, mul_le_mul_of_nonneg_left hi' (hu i), hstep]

private theorem ratio_bounds (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000) :
    let t := ∑ i, u i
    let P := ∏ i, (1 + u i) / (1 - u i)
    1 + 2 * t ≤ P ∧ P ≤ 1 + 2 * t + 4 * t ^ 2 := by
  let t := ∑ i, u i
  have ht₀ : 0 ≤ t := sum_nonneg fun i _ => hu i
  obtain ⟨hX, hX', hR, hR'⟩ := first_order_products hu ht univ
  have hpos : 0 < ∏ i, (1 - u i) := by linarith
  have hsmall : 4 * t ≤ 1 := by linarith
  have hcubic := mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)
  dsimp only
  rw [prod_div_distrib]
  constructor
  · apply (le_div_iff₀ hpos).2
    have hp : 0 ≤ 1 + 2 * t := by linarith
    linarith only [hX, mul_le_mul_of_nonneg_left hR' hp, hcubic, sq_nonneg t]
  · apply (div_le_iff₀ hpos).2
    have hp : 0 ≤ 1 + 2 * t + 4 * t ^ 2 := by linarith [sq_nonneg t]
    linarith only [hX', mul_le_mul_of_nonneg_left hR hp, hcubic]

private theorem first_groups_error (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000)
    (A : Finset I) :
    let t := ∑ i, u i
    let s := ∑ i ∈ A, u i
    let X := ∏ i ∈ A, (1 + u i)
    let R := ∏ i ∈ A, (1 - u i)
    let P := ∏ i, (1 + u i) / (1 - u i)
    |(X - 1) + (P * R - X) / 2 - (P - 1) / 2 -
      ((s ^ 2 - ∑ i ∈ A, u i ^ 2) / 2 - t * s)| ≤ 4 * t ^ 3 := by
  intro t s X R P
  obtain ⟨hs, hst⟩ := mass_bounds hu A
  have ht₀ : 0 ≤ t := hs.trans hst
  obtain ⟨hP, hP'⟩ := ratio_bounds hu ht
  obtain ⟨hlo, hhi⟩ := suffix_bounds hu ht A
  obtain ⟨_, _, hR, hR'⟩ := first_order_products hu ht A
  have hres : 0 ≤ R - 1 + s := by linarith only [hR]
  have hres' : R - 1 + s ≤ t ^ 2 := by
    linarith only [hR', pow_le_pow_left₀ hs hst 2]
  have hmul := mul_le_mul (show P - 1 - 2 * t ≤ 4 * t ^ 2 by linarith only [hP'])
    (show 1 - R ≤ t by linarith only [hlo]) (sub_nonneg.mpr hhi)
    (show 0 ≤ 4 * t ^ 2 by linarith [sq_nonneg t])
  have hmul₀ := mul_nonneg (show 0 ≤ P - 1 - 2 * t by linarith only [hP]) (sub_nonneg.mpr hhi)
  have hquad := (second_order_products hu ht A).trans (pow_le_pow_left₀ hs hst 3)
  rw [abs_le] at hquad ⊢
  constructor
  · linarith only [hquad.1, hmul, mul_nonneg ht₀ hres, pow_nonneg ht₀ 3]
  · linarith only [hquad.2, hmul₀, mul_le_mul_of_nonneg_left hres' ht₀, pow_nonneg ht₀ 3]

private theorem tip_term_error {x y t P r d : ℚ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hy : 0 ≤ y) (hyt : y ≤ t) (hd : 1 / d = t - y + x / 2)
    (hPr : |P * r - 1| ≤ 3 * t) :
    |P * (x / d * r) - ((t - y) * x + 1 / 2 * x ^ 2)| ≤ 9 / 2 * t ^ 2 * x := by
  have ht := hx.trans hxt
  have hl : 0 ≤ x * (t - y + x / 2) := mul_nonneg hx (by linarith)
  have hh : x * (t - y + x / 2) ≤ x * (3 * t / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hx
  rw [div_eq_mul_one_div x d, hd]
  calc
    _ = |(P * r - 1) * (x * (t - y + x / 2))| := by congr 1; ring
    _ ≤ 3 * t * (x * (3 * t / 2)) := by
      rw [abs_mul, abs_of_nonneg hl]
      exact mul_le_mul hPr hh hl (by linarith)
    _ = _ := by ring

private theorem tips_error {y : ℚ} (hu : ∀ i, 0 ≤ u i) (ht : (∑ i, u i) ≤ 1 / 1000)
    (hy : 0 ≤ y) (hyt : y ≤ ∑ i, u i)
    (hc : ∀ i, 1 / c i = (∑ j, u j) - y + u i / 2)
    (hsuffix : ∀ i ∈ A, 1 - (∑ j, u j) ≤ suffix i ∧ suffix i ≤ 1) :
    let t := ∑ i, u i
    let s := ∑ i ∈ A, u i
    let P := ∏ i, (1 + u i) / (1 - u i)
    |P * (∑ i ∈ A, u i / c i * suffix i) -
      ((t - y) * s + 1 / 2 * ∑ i ∈ A, u i ^ 2)| ≤ 9 / 2 * t ^ 3 := by
  intro t s P
  have ht₀ := hy.trans hyt
  obtain ⟨hP, hP'⟩ := ratio_bounds hu ht
  have hP₁ : 1 ≤ P := by linarith
  have hP₂ : P ≤ 1 + 3 * t := by linarith [mul_le_mul_of_nonneg_left ht ht₀]
  have hPr (i : I) (hi : i ∈ A) : |P * suffix i - 1| ≤ 3 * t := by
    obtain ⟨hlo, hhi⟩ := hsuffix i hi
    have h₁ := mul_le_mul_of_nonneg_right hP₁ (show 0 ≤ suffix i by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hhi (show 0 ≤ P by linarith)
    rw [abs_le]
    constructor <;> linarith
  change |P * _ - ((t - y) * (∑ i ∈ A, u i) + _)| ≤ _
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ A).trans ?_
  calc
    _ ≤ ∑ i ∈ A, 9 / 2 * t ^ 2 * u i := by
      apply sum_le_sum
      intro i hi
      exact tip_term_error (hu i) (single_le_sum (fun j _ => hu j) (mem_univ i))
        hy hyt (hc i) (hPr i hi)
    _ ≤ 9 / 2 * t ^ 2 * t := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mass_bounds hu A).2 (by linarith [sq_nonneg t])
    _ = _ := by ring

variable {w : I → ℕ} {T : ℕ} {ε bill : ℚ}

omit [Fintype I] in
private theorem scaled_nonneg (hε : 0 < ε) (hu : ∀ i, u i = ε * w i) (i : I) : 0 ≤ u i := by
  rw [hu]
  exact mul_nonneg hε.le (Nat.cast_nonneg _)

omit [Fintype I] in
private theorem scaled_mass (hu : ∀ i, u i = ε * w i) (S : Finset I) :
    ∑ i ∈ S, u i = ε * (↑(∑ i ∈ S, w i) : ℚ) := by
  simp only [hu, Nat.cast_sum, mul_sum]

private theorem scaled_target_le (hε : 0 < ε) (hT : T ≤ ∑ i, w i)
    (hu : ∀ i, u i = ε * w i) : ε * T ≤ ∑ i, u i := by
  rw [scaled_mass hu]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT) hε.le

private theorem unit_separation {a b : ℕ} (h : a ≠ b) : 1 ≤ ((a : ℚ) - b) ^ 2 := by
  rw [one_le_sq_iff_one_le_abs, le_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (a : ℚ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact Or.inr (by linarith)
  · have h' : (b : ℚ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact Or.inl (by linarith)

variable (hε : 0 < ε) (hT : T ≤ ∑ i, w i) (hu : ∀ i, u i = ε * w i)
  (ht : (∑ i, u i) ≤ 1 / 1000)

include hε hT hu ht

/-- The normalized threshold is strictly positive even before clearing denominators. -/
theorem normalizedThreshold_pos : 0 < normalizedThreshold u ε T := by
  have hu₀ := scaled_nonneg hε hu
  have hy : 0 ≤ ε * T := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hyt := scaled_target_le hε hT hu
  have hy' : ε * T ≤ 1 := by linarith
  unfold normalizedThreshold
  linarith only [(ratio_bounds hu₀ ht).1, hyt, hy, mul_le_mul_of_nonneg_left hy' hy, pow_pos hε 2]

variable (hgap : 12 * (∑ i, u i) ^ 3 < ε ^ 2 / 16)
  (hc : ∀ i, 1 / c i = ε * ((↑(∑ j, w j) : ℚ) - T + (w i : ℚ) / 2))
  (hsuffix : ∀ i ∈ A, 1 - (∑ j, u j) ≤ suffix i ∧ suffix i ≤ 1)
  (hbill : 0 ≤ bill ∧ bill ≤ 2 * (∑ i, u i) ^ 3)

include hc hsuffix hbill

/-- Uniform cubic remainder for every split set. The bound also covers zero total mass. -/
theorem normalizedCost_error :
    let P := ∏ i, (1 + u i) / (1 - u i)
    let a : ℚ := ↑(∑ i ∈ A, w i)
    |normalizedCost u c suffix bill A - (P - 1) / 2 -
      ε ^ 2 / 2 * ((a - T) ^ 2 - (T : ℚ) ^ 2)| ≤ 21 / 2 * (∑ i, u i) ^ 3 := by
  have hu₀ := scaled_nonneg hε hu
  have hy : 0 ≤ ε * T := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hc' (i : I) : 1 / c i = (∑ j, u j) - ε * T + u i / 2 := by
    rw [hc, scaled_mass hu, hu]
    ring
  have hfirst := first_groups_error hu₀ ht A
  have htips := tips_error hu₀ ht hy (scaled_target_le hε hT hu) hc' hsuffix
  dsimp only [normalizedCost] at hfirst htips ⊢
  rw [scaled_mass hu A, abs_le] at hfirst htips
  rw [abs_le]
  have ht₀ := sum_nonneg (s := univ) (fun i _ => hu₀ i)
  constructor
  · linarith only [hfirst.1, htips.1, hbill.1, pow_nonneg ht₀ 3]
  · linarith only [hfirst.2, htips.2, hbill.2]

/-- The strict analytic gap for the positive-weight spider construction. -/
theorem normalizedCost_gap (ht₀ : 0 < ∑ i, u i) :
    let P := ∏ i, (1 + u i) / (1 - u i)
    let a : ℚ := ↑(∑ i ∈ A, w i)
    |normalizedCost u c suffix bill A - (P - 1) / 2 -
      ε ^ 2 / 2 * ((a - T) ^ 2 - (T : ℚ) ^ 2)| < 12 * (∑ i, u i) ^ 3 := by
  exact lt_of_le_of_lt (normalizedCost_error hε hT hu ht hc hsuffix hbill)
    (by linarith only [pow_pos ht₀ 3])

include hgap

/-- The objective misses the threshold strictly on either side, with no possible tie. -/
theorem normalizedCost_separation :
    ((∑ i ∈ A, w i) = T → normalizedCost u c suffix bill A < normalizedThreshold u ε T) ∧
    ((∑ i ∈ A, w i) ≠ T → normalizedThreshold u ε T < normalizedCost u c suffix bill A) := by
  have he := normalizedCost_error hε hT hu ht hc hsuffix hbill
  have ht₀ := sum_nonneg (s := univ) (fun i _ => scaled_nonneg hε hu i)
  dsimp only at he
  rw [abs_le] at he
  unfold normalizedThreshold
  constructor
  · intro h
    rw [h] at he
    linarith only [he.2, hgap, pow_nonneg ht₀ 3, pow_pos hε 2]
  · intro h
    have hunit := mul_le_mul_of_nonneg_left (unit_separation h) (sq_nonneg ε)
    linarith only [he.1, hunit, hgap, pow_nonneg ht₀ 3, pow_pos hε 2]

/-- The strict decision test on a fixed split set is exactly the Subset Sum test. -/
theorem normalizedCost_lt_iff :
    normalizedCost u c suffix bill A < normalizedThreshold u ε T ↔ (∑ i ∈ A, w i) = T := by
  obtain ⟨yes, no⟩ := normalizedCost_separation hε hT hu ht hgap hc hsuffix hbill
  exact ⟨fun h => by_contra fun hn => (no hn).not_ge h.le, yes⟩

theorem normalizedCost_le_iff :
    normalizedCost u c suffix bill A ≤ normalizedThreshold u ε T ↔ (∑ i ∈ A, w i) = T := by
  obtain ⟨yes, no⟩ := normalizedCost_separation hε hT hu ht hgap hc hsuffix hbill
  exact ⟨fun h => by_contra fun hn => (no hn).not_ge h, fun h => (yes h).le⟩

omit hsuffix hbill in
/-- The suffixes and off-hub bills may vary with the entire choice of split set. -/
theorem exists_normalizedCost_lt_iff {suffixes : Finset I → I → ℚ} {bills : Finset I → ℚ}
    (hs : ∀ A, ∀ i ∈ A, 1 - (∑ j, u j) ≤ suffixes A i ∧ suffixes A i ≤ 1)
    (hb : ∀ A, 0 ≤ bills A ∧ bills A ≤ 2 * (∑ i, u i) ^ 3) :
    (∃ A, normalizedCost u c (suffixes A) (bills A) A < normalizedThreshold u ε T) ↔
      ∃ A : Finset I, (∑ i ∈ A, w i) = T :=
  exists_congr fun A => normalizedCost_lt_iff hε hT hu ht hgap hc (hs A) (hb A)

end JoinOrder.TTN.Spider

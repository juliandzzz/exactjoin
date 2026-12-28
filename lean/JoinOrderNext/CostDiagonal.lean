import Mathlib.Algebra.Order.Archimedean.Real.Basic
import JoinOrderNext.CostCalibration
import JoinOrderNext.CostDelta

/-!
# Eliminating the diagonal exception by strict path tests
-/

namespace JoinOrder.CostEquivalence

noncomputable section

variable {cap : Bool} {c : LocalCost} {H : ℚ → ℝ}

private theorem change_row (hn : Normalized cap c (fun p => p ≠ 1)) {x t y z : ℚ}
    (hx : ValidTriple cap x y z) (ht : ValidTriple cap t y z) (hyz : y ≠ z) :
    c x y z = c t y z := by
  have hy := hx.2.1
  have hp := div_pos hx.2.2.1 hy
  have hp1 : z/y ≠ 1 := fun e => hyz ((div_eq_one_iff_eq hy.ne').mp e).symm
  have h (s : ℚ) (hs : ValidTriple cap s y z) : c s y z = c (z/y) y z := by
    have hstep : Step cap s (z/y) := ⟨hs.1, hp, fun hc => (div_le_iff₀ hy).mpr (hs.2.2.2 hc)⟩
    simpa only [div_mul_cancel₀ _ hy.ne'] using hn s (z/y) y hstep hp1 hy
  exact (h x hx).trans (h t ht).symm

/-- At fixed output, change the first input whenever the second differs from the
output. An oversized temporary row therefore connects every non-diagonal pair. -/
private theorem output_away (hs : SymmetricCost c) (hn : Normalized cap c (fun p => p ≠ 1)) :
    ∃ H, OffDiagonal cap c H := by
  let H (z : ℚ) := c (1+z) (1+z) z
  have h {x y z} (hv : ValidTriple cap x y z) (hyz : y ≠ z) : c x y z = H z := by
    have hz := hv.2.2.1
    have hy := hv.2.1
    let X := max (1+z) (z/y)
    have hz1 : z < 1+z := by linarith
    have h1 := hz.trans hz1
    have hX : z < X := hz1.trans_le (le_max_left _ _)
    have hp := hz.trans hX
    have hXy : ValidTriple cap X y z :=
      ⟨hp, hy, hz, fun _ => (div_le_iff₀ hy).mp (le_max_right _ _)⟩
    have hb : 1 ≤ 1+z := by linarith
    have hX1 : ValidTriple cap X (1+z) z :=
      ⟨hp, h1, hz, fun _ => hX.le.trans (le_mul_of_one_le_right hp.le hb)⟩
    have h11 : ValidTriple cap (1+z) (1+z) z :=
      ⟨h1, h1, hz, fun _ => hz1.le.trans (le_mul_of_one_le_right h1.le hb)⟩
    have swap {s t} (ha : ValidTriple cap s t z) : ValidTriple cap t s z :=
      ⟨ha.2.1, ha.1, hz, fun hc => by rw [mul_comm]; exact ha.2.2.2 hc⟩
    rw [change_row hn hv hXy hyz, hs X y z, change_row hn (swap hXy) (swap hX1) hX.ne',
      hs (1+z) X z, change_row hn hX1 h11 hz1.ne']
  refine ⟨H, fun x y z hv hne => ?_⟩
  rcases hne with hx | hy
  · rw [hs x y z]
    exact h ⟨hv.2.1, hv.1, hv.2.2.1, fun hc => by rw [mul_comm]; exact hv.2.2.2 hc⟩ hx
  · exact h hv hy

private theorem slope_pos (hr : Rotation cap c) (ho : OffDiagonal cap c H)
    {a d : ℝ} (ha : ∀ x : ℚ, 0 < x → H x = a * x + d) : 0 < a := by
  have h := hr 3 1 2 3 2 (by norm_num) ⟨by norm_num, by norm_num, fun _ => le_rfl⟩
    ⟨by norm_num, by norm_num, fun _ => le_rfl⟩
  norm_num at h
  rw [ho 3 1 3 (by norm_num [ValidTriple]) (by norm_num),
    ho 2 3 6 (by norm_num [ValidTriple]) (by norm_num),
    ho 2 1 2 (by norm_num [ValidTriple]) (by norm_num),
    ho 3 2 6 (by norm_num [ValidTriple]) (by norm_num),
    ha 2 (by norm_num), ha 3 (by norm_num)] at h
  norm_num at h
  linarith

/-- The diagonal is isolated from equality-only rotations. A multiplier of one
opposed to `z/y` compares its price against *every* neighboring output. -/
private theorem diagonal_cut (hr : Rotation cap c) (ho : OffDiagonal cap c H)
    {y z : ℚ} (hv : ValidTriple cap y y y) (hz : 0 < z) (hne : y ≠ z) :
    c y y y ≤ H z ↔ y ≤ z := by
  have hy := hv.1
  have h1 (hc : cap = true) : 1 ≤ y := by
    apply (mul_le_mul_iff_right₀ hy).mp
    simpa using hv.2.2.2 hc
  have hq := div_pos hz hy
  have hqy := div_mul_cancel₀ z hy.ne'
  have h := hr y y (z/y) 1 (z/y) hy ⟨hy, one_pos, h1⟩ ⟨hq, hq, fun _ => le_rfl⟩
  have hzy : ValidTriple cap (z/y) y z := ⟨hq, hy, hz, fun _ => hqy.ge⟩
  have hyz : ValidTriple cap y z z :=
    ⟨hy, hz, hz, fun hc => le_mul_of_one_le_left hz.le (h1 hc)⟩
  rw [one_mul, one_mul, hqy, ho _ _ _ hzy (.inr hne), ho _ _ _ hyz (.inl hne),
    add_le_add_iff_right, le_div_iff₀ hy, one_mul] at h
  exact h

private theorem close_cut {y : ℚ} {a d v : ℝ} (ha : 0 < a) (hy : 0 < y)
    (h : ∀ z : ℚ, 0 < z → y ≠ z → (v ≤ a * z + d ↔ y ≤ z)) : v = a * y + d := by
  have hy0 : (0 : ℝ) < y := Rat.cast_pos.mpr hy
  rcases lt_trichotomy v (a * y + d) with hlt | he | hgt
  · have hb : max 0 ((v-d)/a) < (y : ℝ) :=
      max_lt hy0 ((div_lt_iff₀ ha).mpr (by linarith))
    obtain ⟨z, hz, hzy⟩ := exists_rat_btwn hb
    obtain ⟨hz0, hzv⟩ := max_lt_iff.mp hz
    have hzy' : z < y := Rat.cast_lt.mp hzy
    apply False.elim (not_le_of_gt hzy' ((h z (Rat.cast_pos.mp hz0) hzy'.ne').mp ?_))
    linarith [(div_lt_iff₀ ha).mp hzv]
  · exact he
  · have hb : (y : ℝ) < (v-d)/a := (lt_div_iff₀ ha).mpr (by linarith)
    obtain ⟨z, hyz, hz⟩ := exists_rat_btwn hb
    have hyz' : y < z := Rat.cast_lt.mp hyz
    have hv := (h z (hy.trans hyz') hyz'.ne).mpr hyz'.le
    linarith [(lt_div_iff₀ ha).mp hz]

theorem normalized_affine (hs : SymmetricCost c) (hr : Rotation cap c) (ht : OutsideTie cap c)
    (hn : Normalized cap c (fun p => p < 1)) :
    ∃ a d : ℝ, 0 < a ∧ ∀ x y z, ValidTriple cap x y z → c x y z = a * z + d := by
  obtain ⟨H, ho⟩ := output_away hs (normalized_ne_one hs hr hn)
  obtain ⟨a, d, he⟩ := (ht.midpoint ho).affine
  have ha := slope_pos hr ho he
  refine ⟨a, d, ha, fun x y z hv => ?_⟩
  by_cases h : x ≠ z ∨ y ≠ z
  · exact (ho _ _ _ hv h).trans (he z hv.2.2.1)
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  apply close_cut ha hv.1
  intro t ht hne
  rw [← he t ht]
  exact diagonal_cut hr ho hv ht hne

end
end JoinOrder.CostEquivalence

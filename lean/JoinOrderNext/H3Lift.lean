import JoinOrderNext.H3Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # The PARTITION lift for the attained incumbent

The last two weights are equal. Opposite signs on them recover the original problem;
for a common sign, only the original weights sharing that sign increase the magnitude
of the imbalance above two.
-/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (p : Input n)

/-- Multiply the original weights by 16 and append two copies of `8W + 1`. -/
def lift : Input (n + 2) where
  w := let a := 8 * (∑ i, p.w i) + 1
       Fin.snoc (Fin.snoc (fun i => 16 * p.w i) a) a
  pos := by
    intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast j =>
      cases j using Fin.lastCases with
      | last => simp
      | cast k => simp [p.pos k]
  nonempty := Nat.succ_pos _

/-- Put all original weights on one side and the two new weights on the other. -/
def refSigns (n : ℕ) : Signs (n + 2) :=
  Fin.snoc (Fin.snoc (fun _ : Fin n => true) false) false

theorem imbalance_gap (hn : ¬p.Yes) (s : Signs n) : 1 ≤ p.imbalance s ^ 2 := by
  let z : ℤ := ∑ i, if s i then (p.w i : ℤ) else -(p.w i : ℤ)
  have hz : p.imbalance s = (z : ℚ) := by
    unfold imbalance z
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    cases s i <;> simp [spin]
  have hne : z ≠ 0 := fun h => hn ⟨s, by simp [hz, h]⟩
  have hsq : 1 ≤ z ^ 2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero hne)
  rw [hz]
  exact_mod_cast hsq

private theorem lift_imbalance (s : Signs n) (a b : Bool) :
    p.lift.imbalance (Fin.snoc (Fin.snoc s a) b) =
      16 * p.imbalance s + (spin a + spin b) * (8 * p.W + 1) := by
  simp only [imbalance, lift, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_sum, W]
  simp_rw [mul_left_comm (spin (s _)) (16 : ℚ), ← Finset.mul_sum]
  ring

private def aligned (s : Signs n) (b : Bool) : ℕ :=
  ∑ i, if s i = b then p.w i else 0

private theorem aligned_zero (s : Signs n) (b : Bool) :
    p.aligned s b = 0 ↔ s = fun _ => !b := by
  rw [aligned, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), funext_iff]
  apply forall_congr'
  intro i
  cases b <;> cases s i <;> simp [(p.pos i).ne']

private theorem equal_signs_sq (s : Signs n) (b : Bool) :
    p.lift.imbalance (Fin.snoc (Fin.snoc s b) b) ^ 2 = (2 + 32 * (p.aligned s b : ℚ)) ^ 2 := by
  have h : p.imbalance s + spin b * p.W = 2 * spin b * p.aligned s b := by
    simp only [imbalance, W, aligned, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases b <;> cases s i <;> simp [spin] <;> ring
  rw [lift_imbalance, eq_sub_of_add_eq h]
  cases b <;> simp [spin] <;> ring

theorem ref_sq : p.lift.imbalance (refSigns n) ^ 2 = 4 := by
  rw [refSigns, equal_signs_sq, (p.aligned_zero (fun _ => true) false).mpr rfl]
  norm_num

theorem lift_gap (hn : ¬p.Yes) (s : Signs (n + 2)) :
    s = refSigns n ∨ s = (fun i => !(refSigns n i)) ∨ 9 ≤ p.lift.imbalance s ^ 2 := by
  cases s using Fin.snocCases with | snoc t b =>
  cases t using Fin.snocCases with | snoc u a =>
  by_cases hab : a = b
  · subst a
    by_cases hz : p.aligned u b = 0
    · rw [(p.aligned_zero u b).mp hz]
      cases b
      · exact Or.inl rfl
      · right; left
        change _ = Bool.not ∘ refSigns n
        rw [refSigns, Fin.comp_snoc, Fin.comp_snoc]
        rfl
    · right; right
      rw [equal_signs_sq]
      have h : (1 : ℚ) ≤ p.aligned u b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith
  · right; right
    have h : spin a + spin b = 0 := by
      rw [Bool.eq_not_of_ne hab]
      cases b <;> norm_num [spin]
    rw [lift_imbalance, h, zero_mul, add_zero, mul_pow]
    linarith [p.imbalance_gap hn u]

theorem lift_yes : p.Yes ↔ p.lift.Yes := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨Fin.snoc (Fin.snoc s true) false, ?_⟩
    rw [lift_imbalance, hs]
    norm_num [spin]
  · rintro ⟨s, hs⟩
    by_contra hn
    have hflip : ∀ b, spin (!b) = -spin b := by intro b; cases b <;> norm_num [spin]
    have hneg : p.lift.imbalance (fun i => !(refSigns n i)) = -p.lift.imbalance (refSigns n) := by
      simp only [imbalance, hflip, neg_mul, sum_neg_distrib]
    have h4 := p.ref_sq
    rcases p.lift_gap hn s with rfl | rfl | h
    · norm_num [hs] at h4
    · rw [hneg, neg_eq_zero] at hs
      norm_num [hs] at h4
    · norm_num [hs] at h

end
end JoinOrder.H3.Input

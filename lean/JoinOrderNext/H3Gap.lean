import JoinOrderNext.H3Bounds
import JoinOrderNext.H3Energy
import JoinOrderNext.H3Error
import JoinOrderNext.H3Lift
import JoinOrderNext.H3Linear
import JoinOrderNext.H3Window

/-! # Exact binary and attained thresholds

For the attained threshold, the two complementary masks with known imbalance
two need not have identical prices: only the quadratic term is symmetric. We
therefore compare their **exact** rational prices, not their linearizations. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

namespace Input
variable {n : ℕ} (p : Input n)

/-- The cheaper of two explicit complementary orientation witnesses. -/
def incumbent : ℚ :=
  min (p.lift.direct (lock (refSigns n))) (p.lift.direct (lock fun i => !(refSigns n i)))

theorem incumbent_mask : ∃ z, p.lift.direct z = p.incumbent := by
  unfold incumbent
  rcases min_choice (p.lift.direct (lock (refSigns n)))
      (p.lift.direct (lock fun i => !(refSigns n i))) with h | h <;> exact ⟨_, h.symm⟩

variable [NeZero n]

theorem calibrated : p.Calibrated := by
  intro z
  have h := p.error_bound p.bounds (p.products p.bounds) z
  rw [p.linear_eq p.bounds] at h
  unfold center
  convert h using 3
  ring

theorem cap_range : 2 * p.M < p.cap ∧ p.cap < 4 * p.M := by
  apply p.cap_window p.bounds (p.products p.bounds) p.calibrated
  simpa [imbalance, W, spin] using p.locked_energy (fun _ => true)

theorem direct_range (z : Mask n) : 2 * p.M < p.direct z ∧ p.direct z < 4 * p.M := by
  obtain ⟨h, u⟩ := p.direct_window p.bounds (p.products p.bounds) z
  exact ⟨by linarith [p.bounds.m], u⟩

theorem binary_yes (hy : p.Yes) : ∃ z, p.direct z < p.cap := by
  obtain ⟨s, hs⟩ := hy
  refine ⟨lock s, ?_⟩
  have h := (abs_lt.mp (p.calibrated (lock s))).2
  rw [p.locked_energy, hs] at h
  unfold cap
  linarith [p.bounds.eps]

theorem binary_no (hn : ¬p.Yes) (z : Mask n) : p.cap < p.direct z := by
  have gap : p.target + 2 / 7 ≤ p.energy z := by
    by_cases hz : ∃ s, z = lock s
    · obtain ⟨s, rfl⟩ := hz
      rw [p.locked_energy]
      linarith [p.imbalance_gap hn s]
    · linarith [p.energy_lower z hz]
  have h := (abs_lt.mp (p.calibrated z)).1
  unfold cap
  linarith [p.bounds.eps, mul_le_mul_of_nonneg_left gap p.bounds.eps.le]

private theorem smaller_energy {z z' : Mask n} (gap : p.energy z + 1 ≤ p.energy z') :
    p.direct z < p.direct z' := by
  have h := (abs_lt.mp (p.calibrated z)).2
  have h' := (abs_lt.mp (p.calibrated z')).1
  linarith [p.bounds.eps, mul_le_mul_of_nonneg_left gap p.bounds.eps.le]

omit [NeZero n] in
theorem incumbent_range : 2 * p.lift.M < p.incumbent ∧ p.incumbent < 4 * p.lift.M := by
  obtain ⟨z, hz⟩ := p.incumbent_mask
  rw [← hz]
  exact p.lift.direct_range z

omit [NeZero n] in
theorem incumbent_yes (hy : p.Yes) : ∃ z, p.lift.direct z < p.incumbent := by
  obtain ⟨s, hs⟩ := p.lift_yes.mp hy
  have hflip : ∀ b, spin (!b) = -spin b := by intro b; cases b <;> norm_num [spin]
  have hneg : p.lift.imbalance (fun i => !(refSigns n i)) = -p.lift.imbalance (refSigns n) := by
    simp only [imbalance, hflip, neg_mul, sum_neg_distrib]
  refine ⟨lock s, lt_min (p.lift.smaller_energy ?_) (p.lift.smaller_energy ?_)⟩
  · rw [locked_energy, locked_energy, hs, p.ref_sq]
    linarith
  · rw [locked_energy, locked_energy, hs, hneg, neg_sq, p.ref_sq]
    linarith

omit [NeZero n] in
theorem incumbent_no (hn : ¬p.Yes) (z : Mask (n + 2)) : p.incumbent ≤ p.lift.direct z := by
  unfold incumbent
  by_cases hz : ∃ s, z = lock s
  · obtain ⟨s, rfl⟩ := hz
    rcases p.lift_gap hn s with rfl | rfl | gap
    · exact min_le_left _ _
    · exact min_le_right _ _
    refine (min_le_left _ _).trans (p.lift.smaller_energy ?_).le
    rw [locked_energy, locked_energy, p.ref_sq]
    linarith
  · refine (min_le_left _ _).trans (p.lift.smaller_energy ?_).le
    rw [locked_energy, p.ref_sq]
    linarith [p.lift.energy_lower _ hz]

end Input

end
end JoinOrder.H3

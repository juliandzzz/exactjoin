import JoinOrderNext.TreeClsHardSigned

namespace JoinOrder.TreeClsHard

open Finset StrongHardnessComplete QueryGraph
open scoped Classical
noncomputable section

/-! The relative error is proved entirely over ℚ, including for the smooth generator. -/

/-- A quadratic remainder bound on the interval `0 ≤ nδ ≤ 1`. -/
theorem power_remainder (δ : ℚ) (hd : 0 ≤ δ) (n : ℕ) (hn : (n : ℚ) * δ ≤ 1) :
    0 ≤ (1 + δ)^n - 1 - n * δ ∧ (1 + δ)^n - 1 - n * δ ≤ ((n : ℚ) * δ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hn0 : 0 ≤ (n : ℚ) * δ := by positivity
    have hn1 : (n : ℚ) * δ ≤ 1 := by linarith
    obtain ⟨hl, hu⟩ := ih hn1
    rw [pow_succ]
    have h1 : 0 ≤ 1 + δ := by positivity
    constructor
    · linarith only [mul_nonneg hl h1, mul_nonneg hn0 hd]
    · have h2 := mul_le_mul_of_nonneg_right hn1 (mul_nonneg hn0 hd)
      linarith only [mul_le_mul_of_nonneg_right hu h1, h2, sq_nonneg δ]

private theorem support_remainder (r Z k : ℕ) (hr : 0 < r) (hk : k ≤ Z)
    (δ : ℚ) (hd : 0 < δ) (hdH : δ ≤ 1 / (16 * r * ((Z : ℚ) + 1)^2)) :
    0 ≤ ((1 + δ)^k - 1) / δ - k ∧
      ((1 + δ)^k - 1) / δ - k ≤ 1 / (8 * r) := by
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
  have hz : (k : ℚ) ≤ Z := by exact_mod_cast hk
  have hZ : 0 ≤ (Z : ℚ) := by positivity
  have hH := (le_div_iff₀ (by positivity : 0 < 16 * (r : ℚ) * ((Z : ℚ) + 1)^2)).mp hdH
  have hK : (k : ℚ) * δ ≤ 1 := by
    rw [mul_comm]
    apply le_trans _ hH
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact (show (k : ℚ) ≤ (Z + 1 : ℚ)^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  obtain ⟨hl, hu⟩ := power_remainder δ hd.le k hK
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by linarith)), ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ hd]
  have hsmall : (k : ℚ)^2 * δ ≤ 1 / (8 * r) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * (r : ℚ))]
    calc
      _ = δ * (8 * r * (k : ℚ)^2) := by ring
      _ ≤ δ * (16 * r * ((Z : ℚ) + 1)^2) := by
        gcongr <;> linarith
      _ ≤ 1 := hH
  linarith only [hu, mul_le_mul_of_nonneg_right hsmall hd.le]

section Exponential
variable {R : Type} [Fintype R] [DecidableEq R]
variable (E : R → R → Prop) (a : R → ℕ) (w : R → ℤ) (g M : ℚ)

def liftBase (v : R) : ℚ := M * g ^ a v

def liftFactor (v : R) : ℚ := g ^ (w v - (a v : ℤ)) / M

/-- Induced edges are indexed by their children, as in `encoded`. -/
def liftProblem : Problem R where
  Adj := E
  card S := (∏ v ∈ S, liftBase a g M v) *
    ∏ v ∈ S.filter (fun v => ∃ u ∈ S, E u v), liftFactor a w g M v

theorem lift_card_pos (hg : 0 < g) (hM : 0 < M) (S : Finset R) :
    0 < (liftProblem E a w g M).card S := by
  simp only [liftProblem, liftBase, liftFactor]
  exact mul_pos (prod_pos fun _ _ => by positivity)
    (prod_pos fun _ _ => div_pos (zpow_pos hg _) hM)

omit [Fintype R] [DecidableEq R] in
/-- Attachment in either direction lies in the same cyclic multiplicative subgroup. -/
theorem lift_attachment (hg : 0 < g) (hM : 0 < M) (x y : R) :
    liftBase a g M x * liftFactor a w g M y = g ^ ((a x : ℤ) + (w y - a y)) := by
  rw [liftBase, liftFactor, zpow_add₀ hg.ne', zpow_natCast]
  field_simp

omit [Fintype R] [DecidableEq R] in
theorem lift_forward (hg : 0 < g) (hM : 0 < M) (v : R) :
    liftBase a g M v * liftFactor a w g M v = g ^ w v := by
  rw [lift_attachment a w g M hg hM, add_sub_cancel]

/-- Telescoping at the unique vertex with no incoming edge inside the support.
This includes singleton supports, whose exponent is the top penalty alone. -/
theorem lift_rooted (hg : 0 < g) (hM : 0 < M) (S : Finset R) (z : R) (hz : z ∈ S)
    (htop : S.filter (fun v => ∃ u ∈ S, E u v) = S.erase z) :
    (liftProblem E a w g M).card S = M * g ^ ((a z : ℤ) + ∑ v ∈ S.erase z, w v) := by
  have hp (U : Finset R) : (∏ v ∈ U, g ^ w v) = g ^ (∑ v ∈ U, w v) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert v U hv ih => rw [prod_insert hv, sum_insert hv, zpow_add₀ hg.ne', ih]
  simp only [liftProblem, htop, ← mul_prod_erase S (liftBase a g M) hz,
    mul_assoc, ← prod_mul_distrib, lift_forward a w g M hg hM, hp]
  rw [liftBase, zpow_add₀ hg.ne', zpow_natCast, mul_assoc]

theorem valid_reprice {p q : Problem R} (h : p.Adj = q.Adj) (t : JoinTree R) :
    IsValidPlan p t ↔ IsValidPlan q t := by
  have hnc : NoCrossProducts p t ↔ NoCrossProducts q t := by
    induction t with
    | leaf => simp [NoCrossProducts]
    | join l r ihl ihr => simp only [NoCrossProducts, HasCrossingEdge, CrossAdj, h, ihl, ihr]
  exact and_congr_right' hnc

private theorem charge_le_mass (S : Finset R) (z : R) (hz : z ∈ S) (k : ℕ)
    (hk : (k : ℤ) = a z + ∑ v ∈ S.erase z, w v) : k ≤ mass a w := by
  have h : k ≤ a z + ∑ v ∈ S.erase z, (w v).natAbs := by
    apply Int.ofNat_le.mp
    rw [hk, Nat.cast_add, Nat.cast_sum]
    exact add_le_add_right (sum_le_sum fun v _ => by rw [Nat.cast_natAbs]; exact le_abs_self _) _
  apply h.trans
  apply le_trans _ (sum_le_sum_of_subset (f := fun v => a v + (w v).natAbs) (subset_univ S))
  rw [← add_sum_erase S (fun v => a v + (w v).natAbs) hz]
  exact Nat.add_le_add (Nat.le_add_right _ _) (sum_le_sum fun _ _ => Nat.le_add_left _ _)

/-- Uniform error in additive units for *any* sufficiently small positive increment. -/
theorem lift_error (A : Finset R → ℕ) (hr : 0 < Fintype.card R)
    (hg : 1 < g) (hsmall : g ≤ 1 + 1 / (scale a w : ℚ)) (hM : 0 < M)
    (hc : ∀ l r : JoinTree R, On (encoded E a w) (l.leafSet ∪ r.leafSet) (.join l r) →
      let S := l.leafSet ∪ r.leafSet
      let U := S.filter (fun v => ∃ u ∈ S, E u v)
      ∃ z ∈ S, U = S.erase z ∧ ((A S : ℤ) = a z + ∑ v ∈ U, w v))
    (t : JoinTree R) (ht : IsValidPlan (liftProblem E a w g M) t) :
    let ρ := (COut (liftProblem E a w g M) t / M - ((Fintype.card R - 1 : ℕ) : ℚ)) /
      (g - 1) - addCost A t
    0 ≤ ρ ∧ ρ < 1 / 8 := by
  let ε := 1 / (8 * (Fintype.card R : ℚ))
  have hd : 0 < g - 1 := sub_pos.mpr hg
  have hdH : g - 1 ≤ 1 / (16 * (Fintype.card R : ℚ) * ((mass a w : ℚ) + 1)^2) := by
    unfold scale at hsmall
    push_cast at hsmall
    linarith
  let p := liftProblem E a w g M
  have bound (u : JoinTree R) (hu : On (encoded E a w) u.leafSet u) :
      let ρ := (COut p u / M - ((u.leafSet.card - 1 : ℕ) : ℚ)) / (g - 1) - addCost A u
      0 ≤ ρ ∧ ρ ≤ ((u.leafSet.card - 1 : ℕ) : ℚ) * ε := by
    induction u with
    | leaf _ => simp [addCost]
    | join l r ihl ihr =>
      rw [JoinTree.leafSet_join] at hu ⊢
      obtain ⟨hl, hr', hs⟩ := joinChildren hu
      obtain ⟨hn, hnl, hnr⟩ := legalCard hs
      have hjoins : (l.leafSet ∪ r.leafSet).card - 1 =
          1 + (l.leafSet.card - 1) + (r.leafSet.card - 1) := by omega
      obtain ⟨z, hz, hU, hAz⟩ := hc l r hu
      rw [hU] at hAz
      have hroot := lift_rooted E a w g M (by linarith) hM _ z hz hU
      rw [← hAz, zpow_natCast] at hroot
      have herr := support_remainder _ _ _ hr (charge_le_mass a w _ z hz _ hAz) _ hd hdH
      rw [show 1 + (g - 1) = g by ring] at herr
      specialize ihl hl
      specialize ihr hr'
      simp only [COut_join, addCost, hjoins, Nat.cast_add, Nat.cast_one, add_div,
        sub_div, p, hroot, mul_div_cancel_left₀ _ hM.ne', ε] at ihl ihr herr ⊢
      constructor <;> linarith only [ihl, ihr, herr]
  have ht' := (valid_reprice (p := p) (q := encoded E a w) rfl t).mp ht
  have h := bound t ⟨rfl, ht'.1.1, ht'.2⟩
  rw [ht'.1.2, card_univ] at h
  have hlt : ((Fintype.card R - 1 : ℕ) : ℚ) < Fintype.card R := by
    exact_mod_cast Nat.sub_lt hr (by decide : 0 < 1)
  exact ⟨h.1, h.2.trans_lt (calc
    _ < (Fintype.card R : ℚ) * ε := mul_lt_mul_of_pos_right hlt (by unfold ε; positivity)
    _ = 1 / 8 := by unfold ε; field_simp)⟩

end Exponential

end
end JoinOrder.TreeClsHard

import JoinOrderNext.TreeClsHardLift

namespace JoinOrder.TreeClsHard

open Finset StrongHardnessComplete QueryGraph
open scoped Classical
noncomputable section

/-! `ApproximationDecides` uses a fixed half-integer cutoff. A positive change of
cost units preserves every relative approximation, and only scales that cutoff. -/

section Rescale
variable {R : Type} [Fintype R] [DecidableEq R] (p : Problem R) (μ : ℚ)

def inUnits : Problem R where
  Adj := p.Adj
  card S := p.card S / μ

theorem cout_inUnits (t : JoinTree R) : COut (inUnits p μ) t = COut p t / μ := by
  induction t with
  | leaf => simp
  | join l r ihl ihr => simp only [COut_join, ihl, ihr, add_div]; rfl

private theorem valid_units (t : JoinTree R) : IsValidPlan (inUnits p μ) t ↔ IsValidPlan p t :=
  valid_reprice (p := inUnits p μ) (q := p) rfl t

private theorem optimum_units (hμ : 0 < μ) (z : ℚ) :
    IsOptimumValue (inUnits p μ) (z / μ) ↔ IsOptimumValue p z := by
  simp only [IsOptimumValue, valid_units, cout_inUnits, div_left_inj' hμ.ne',
    div_le_div_iff_of_pos_right hμ]

/-- The approximation decision guarantee on the actual (unscaled) problem. -/
structure RelativeDecision (Y : Prop) (D N : ℕ) : Prop where
  normalized : ApproximationDecides Y (inUnits p μ) D N
  accuracy : 1 / epsilon D ≤ (N : ℚ)
  optima : ∃ z, IsOptimumValue p z ∧ IsProperOptimumValue p (z - rootCharge p univ)
  inclusive : ∀ t, IsValidPlan p t → ∀ z, IsOptimumValue p z →
    COut p t ≤ (1 + epsilon D) * z → (Y ↔ COut p t < μ * cap D)
  proper : ∀ t, IsValidPlan p t → ∀ z, IsProperOptimumValue p z →
    properCost p t ≤ (1 + epsilon D) * z →
    (Y ↔ properCost p t < μ * cap D - rootCharge p univ)

theorem relative_of_gap {Y : Prop} {D N : ℕ} (hμ : 0 < μ)
    (h : Gap Y (inUnits p μ) D) (hN : 8 * (D + 1) ≤ N) : RelativeDecision p μ Y D N := by
  have ha := h.approximation_decides hN
  have inc (t : JoinTree R) (ht : IsValidPlan p t) (z : ℚ) (hz : IsOptimumValue p z)
      (hb : COut p t ≤ (1 + epsilon D) * z) : Y ↔ COut p t < μ * cap D := by
    have hh := h.approx_out ((valid_units p μ t).mpr ht) ((optimum_units p μ hμ z).mpr hz)
    rw [cout_inUnits, ← mul_div_assoc, div_le_div_iff_of_pos_right hμ, div_lt_iff₀ hμ,
      mul_comm (cap D)] at hh
    exact hh hb
  refine ⟨ha, ha.1, ?_, inc, ?_⟩
  · obtain ⟨z, hz, _⟩ := h.optima
    have ho := (optimum_units p μ hμ (z * μ)).mp (by rwa [mul_div_cancel_right₀ _ hμ.ne'])
    exact ⟨_, ho, (proper_optimum_iff _).mpr (by rwa [sub_add_cancel])⟩
  · intro t ht z hz hb
    have hr : 0 ≤ rootCharge p univ := by
      unfold rootCharge
      split
      · exact le_rfl
      · have hv : 0 ≤ p.card univ / μ := h.nonneg _
        simpa using (le_div_iff₀ hμ).mp hv
    have he : 0 < epsilon D := by unfold epsilon; positivity
    rw [properCost, ht.1.2] at hb ⊢
    rw [sub_lt_sub_iff_right]
    exact inc t ht _ ((proper_optimum_iff z).mp hz) (by linarith [mul_nonneg he.le hr])

end Rescale

section Gadget
variable {s n : ℕ} (m : NMTSInstance n) (f : Leg n → Fin s) (g M : ℚ)

abbrev lifted := liftProblem (edge f) (m.bases s) (m.steps s) g M

def height (s : ℕ) := scale (m.bases s) (m.steps s)

/-- Decision threshold for arbitrary generator `g`. -/
def liftCap (s : ℕ) (g M : ℚ) :=
  M * (((Fintype.card (V s (Leg n)) - 1 : ℕ) : ℚ) + cap (m.additiveTarget s) * (g - 1))

theorem valid_lifted (t : JoinTree (V s (Leg n))) :
    IsValidPlan (lifted m f g M) t ↔ IsValidPlan (m.query f) t :=
  valid_reprice (p := lifted m f g M) (q := m.query f) rfl t

theorem lifted_error (hs : 0 < s) (hg : 1 < g) (hsmall : g ≤ 1 + 1 / (height m s : ℚ))
    (hM : 0 < M) (t : JoinTree (V s (Leg n))) (ht : IsValidPlan (lifted m f g M) t) :
    let ρ := (COut (lifted m f g M) t / M - ((Fintype.card (V s (Leg n)) - 1 : ℕ) : ℚ)) /
      (g - 1) - addCost (m.additive s) t
    0 ≤ ρ ∧ ρ < 1 / 8 := by
  refine lift_error _ _ _ _ _ _ (by rw [NMTSInstance.card_V]; omega) hg hsmall hM
    (support_charge m.X m.Y m.D m.portPenalty f ?_) t ht
  exact fun e => by have := m.penalty_pos e; omega

theorem lifted_decision (hs : 0 < s) (hg : 1 < g) (hsmall : g ≤ 1 + 1 / (height m s : ℚ))
    (hM : 0 < M) : m.HasMatching ↔
    ∃ t, IsValidPlan (lifted m f g M) t ∧ COut (lifted m f g M) t < liftCap m s g M := by
  have compare (t) : COut (lifted m f g M) t < liftCap m s g M ↔
      (COut (lifted m f g M) t / M - ((Fintype.card (V s (Leg n)) - 1 : ℕ) : ℚ)) /
        (g - 1) < (m.additiveTarget s : ℚ) + 1 / 2 := by
    rw [div_lt_iff₀ (sub_pos.mpr hg), sub_lt_iff_lt_add, div_lt_iff₀ hM]
    unfold liftCap cap
    rw [mul_comm M, add_comm _ (_ * (g - 1))]
  constructor
  · intro hm
    obtain ⟨t, ht, hc⟩ := m.additive_yes f hs hm
    have hv := (valid_lifted m f g M t).mpr ht
    refine ⟨t, hv, (compare t).mpr ?_⟩
    have h := (lifted_error m f g M hs hg hsmall hM t hv).2
    rw [hc] at h
    linarith
  · rintro ⟨t, ht, hc⟩
    by_contra hm
    have ha : (m.additiveTarget s : ℚ) + 1 ≤ addCost (m.additive s) t := by
      exact_mod_cast m.additive_no f hs hm t ((valid_lifted m f g M t).mp ht)
    linarith only [ha, (compare t).mp hc, (lifted_error m f g M hs hg hsmall hM t ht).1]

theorem mass_height (hs : 0 < s) : mass (m.bases s) (m.steps s) + 2 ≤ height m s :=
  scale_lower _ _ (by rw [NMTSInstance.card_V]; omega)

theorem height_positive (hs : 0 < s) : 0 < (height m s : ℚ) := by
  have := mass_height m hs
  exact_mod_cast (show 0 < height m s by omega)

def generator (s : ℕ) : ℚ := 1 + 1 / (height m s : ℚ)

def multiplier (s : ℕ) : ℚ := (height m s : ℚ) ^ (mass (m.bases s) (m.steps s) + 1)

abbrev rankProblem := lifted m f (generator m s) (multiplier m s)

theorem generator_gt (hs : 0 < s) : 1 < generator m s := by
  have := height_positive m hs
  unfold generator
  exact lt_add_of_pos_right _ (by positivity)

theorem multiplier_pos (hs : 0 < s) : 0 < multiplier m s := pow_pos (height_positive m hs) _

theorem rank_error (hs : 0 < s) (t : JoinTree (V s (Leg n))) (ht : IsValidPlan (rankProblem m f) t) :
    let ρ := COut (rankProblem m f) t / multiplier m s - ((Fintype.card (V s (Leg n)) - 1 : ℕ) : ℚ)
      - (addCost (m.additive s) t : ℚ) / height m s
    0 ≤ ρ ∧ ρ < 1 / (8 * height m s : ℚ) := by
  have h := lifted_error m f _ _ hs (generator_gt m hs) le_rfl (multiplier_pos m hs) t ht
  simp only [generator, add_sub_cancel_left, div_div_eq_mul_div, div_one] at h
  have hp := height_positive m hs
  simp only [rankProblem, generator]
  rw [← div_div]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith only [h]
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
    linarith only [h]


def rankUnit (s : ℕ) : ℚ := multiplier m s / height m s

theorem rank_unit_pos (hs : 0 < s) : 0 < rankUnit m s :=
  div_pos (multiplier_pos m hs) (height_positive m hs)

/-- The gap threshold uses units `M/H`, not `M` or the unscaled unary cutoff. -/
theorem rank_cap_eq (hs : 0 < s) :
    liftCap m s (generator m s) (multiplier m s) = rankUnit m s * cap (m.offset s) := by
  have hp := height_positive m hs
  unfold liftCap cap rankUnit generator NMTSInstance.offset
  rw [add_sub_cancel_left]
  push_cast
  unfold height at *
  field_simp
  ring

theorem rank_gap (hs : 0 < s) :
    Gap m.HasMatching (inUnits (rankProblem m f) (rankUnit m s)) (m.offset s) := by
  let p := inUnits (rankProblem m f) (rankUnit m s)
  have hv (t) : IsValidPlan p t ↔ IsValidPlan (m.query f) t :=
    valid_reprice (p := p) (q := m.query f) rfl t
  have he (t) (ht : IsValidPlan p t) :
      let ρ := COut p t - (((Fintype.card (V s (Leg n)) - 1 : ℕ) : ℚ) * height m s +
        addCost (m.additive s) t)
      0 ≤ ρ ∧ ρ < 1 / 8 := by
    have h := lifted_error m f _ _ hs (generator_gt m hs) le_rfl (multiplier_pos m hs) t
      ((valid_units _ _ _).mp ht)
    simp only [p, cout_inUnits, rankUnit, rankProblem, generator, add_sub_cancel_left,
      div_div_eq_mul_div, div_one] at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    constructor <;> linarith only [h]
  refine ⟨?_, ?_, ?_, fun S => (div_pos (lift_card_pos _ _ _ _ _
    (zero_lt_one.trans (generator_gt m hs)) (multiplier_pos m hs) S) (rank_unit_pos m hs)).le⟩
  · obtain ⟨t, ht⟩ := (m.query_gap f hs).feasible
    exact ⟨t, (hv t).mpr ht⟩
  · intro hm
    obtain ⟨t, ht, hc⟩ := m.additive_yes f hs hm
    refine ⟨t, (hv t).mpr ht, ?_⟩
    have hu := (he t ((hv t).mpr ht)).2
    rw [hc] at hu
    simp only [NMTSInstance.offset, Nat.cast_add, Nat.cast_mul, height, p] at hu ⊢
    linarith
  · intro hm t ht
    have ha : (m.additiveTarget s : ℚ) + 1 ≤ addCost (m.additive s) t := by
      exact_mod_cast m.additive_no f hs hm t ((hv t).mp ht)
    have hl := (he t ht).1
    simp only [NMTSInstance.offset, Nat.cast_add, Nat.cast_mul, height, p] at hl ⊢
    linarith

end Gadget

end
end JoinOrder.TreeClsHard

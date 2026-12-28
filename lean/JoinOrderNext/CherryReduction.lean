import JoinOrderNext.CherryPacking
import JoinOrderNext.CherryPrice
import JoinOrderNext.CherryProjection
import JoinOrderNext.CherryShape

/-! # Exact cost shift and unary hardness transfer from the spider reduction -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete
noncomputable section
open scoped Classical

variable (u : ThreePartitionInstance) {A : Type} [Fintype A] [DecidableEq A]
  (W : SimpleGraph A) (o : A)

/-- The extra joins in a core of order `k`. -/
def hubOffset (k : ℕ) := (k - 1) * M u

def hubD (k : ℕ) := spiderD u + hubOffset u k

/-- For a fixed witness of order `k`, a linear enlargement of the polynomial
unary bound of Theorem 3.2. The arguments `a, B` specify the 3-Partition size. -/
def hubBound (k a B : ℕ) := unaryBound a B + 8 * (k * unaryBound a B) + k

theorem hub_cap (k : ℕ) : cap (hubD u k) = spiderCap u + (hubOffset u k : ℚ) := by
  simp only [hubD, cap, spiderCap, Nat.cast_add]
  ring

private theorem hub_bound_base (k a B : ℕ) : unaryBound a B ≤ hubBound k a B := by
  unfold hubBound
  omega

private theorem hub_accuracy (k : ℕ) : 8 * (hubD u k + 1) ≤ hubBound k u.k u.B := by
  have h := spider_unary u
  have hm : M u ≤ unaryBound u.k u.B :=
    (Nat.le_add_right _ _).trans (h.base (.inl 0)).2
  have hoff : hubOffset u k ≤ k * unaryBound u.k u.B :=
    Nat.mul_le_mul (Nat.sub_le _ _) hm
  have ha := h.accuracy
  unfold hubD hubBound
  omega

omit [DecidableEq A] in
private theorem hub_size : Fintype.card (HubV A u) ≤ hubBound (Fintype.card A) u.k u.B := by
  have h := (spider_unary u).vertices
  rw [spider_vertices] at h
  simp only [HubV, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Leg,
    Fintype.card_fin, hubBound]
  rw [pow_two] at h
  omega

private theorem cap_control {D N : ℕ} (h : 8 * (D + 1) ≤ N) :
    Small N (cap D) ∧ cap D ≤ N := by
  constructor
  · have hc : cap D = Rat.divInt (↑(2 * D + 1 : ℕ)) 2 := by
      rw [Rat.divInt_eq_div, cap]
      push_cast
      ring
    rw [StrongHardnessComplete.Small, hc, Rat.num_divInt, Rat.den_divInt,
      ite_eq_right (by decide : (2 : ℤ) ≠ 0),
      Int.sign_eq_one_of_pos (by decide : (0 : ℤ) < 2), one_mul]
    exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans (by rw [Int.natAbs_natCast]; omega),
      (Nat.div_le_self _ _).trans (by norm_num; omega)⟩
  · have hq : (D : ℚ) + 1 ≤ N := by exact_mod_cast (show D + 1 ≤ N by omega)
    unfold cap
    linarith

/-- The lower side of the uniform encoding estimate is needed even on YES
instances: the `Gap.no` implication alone would not force the core to appear. -/
theorem spider_floor {t : JoinTree (SpiderV u.n)} (ht : IsValidPlan (spiderProblem u) t) :
    (spiderD u : ℚ) - 1 / 4 < COut (spiderProblem u) t := by
  let f : Leg u.n → Fin 1 := fun _ => 0
  have herr := (abs_lt.mp ((toNMTS u).uniform_error f (by decide) t ht)).1
  have hl := ((toNMTS u).additive_lower f (by decide) t ht).1
  have hlq := Nat.cast_le (α := ℚ) |>.mpr hl
  change (((toNMTS u).offset 1 : ℕ) : ℚ) - 1 / 4 < COut ((toNMTS u).query f) t
  unfold NMTSInstance.offset
  simp only [Nat.cast_add] at herr ⊢
  linarith only [herr, hlq]

/-- Internal plans are independent of their own cost table. The mapped plan
occupies precisely the core in the expanded query. -/
theorem map_core_plan {p : Problem A} (hg : queryGraph p = W) {b : JoinTree A}
    (hb : IsValidPlan p b) : On (expanded u W o) (core A u) (b.map Sum.inl) := by
  refine ⟨by rw [JoinTree.leafSet_map, hb.1.2]; rfl,
    by rw [JoinTree.leaves_map]; exact hb.1.1.map Sum.inl_injective, ?_⟩
  suffices ∀ t : JoinTree A, On p t.leafSet t → NoCrossProducts (expanded u W o) (t.map Sum.inl)
    from this b ⟨rfl, hb.1.1, hb.2⟩
  intro t ht
  induction t with
  | leaf => trivial
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, ⟨x, hx, y, hy, hxy⟩, _⟩ := joinChildren ht
    refine ⟨?_, ihl hl, ihr hr⟩
    rw [JoinTree.leafSet_map, JoinTree.leafSet_map]
    refine ⟨.inl x, mem_image_of_mem _ hx, .inl y, mem_image_of_mem _ hy, Or.inl ?_⟩
    change W.Adj x y
    rw [← hg]
    exact ⟨fun h => disjoint_left.mp hd hx (h.symm ▸ hy), hxy⟩

theorem hub_projection (hw : W.IsTree) {t : JoinTree (HubV A u)}
    (ht : IsValidPlan (expanded u W o) t) :
    ∃ s, project u o t = some s ∧ IsValidPlan (spiderProblem u) s ∧
      COut (expanded u W o) t ≥ COut (spiderProblem u) s + (hubOffset u (Fintype.card A) : ℚ) +
        (if HasSupport t (core A u) then 0 else 1) := by
  simpa only [hubOffset, Nat.cast_mul] using
    project_lower (cardLaw u W o (expanded_tree u W o hw)) ht

theorem replace_port (hw : W.IsTree) {b : JoinTree (HubV A u)}
    (hb : On (expanded u W o) (core A u) b) {s : JoinTree (SpiderV u.n)}
    (hs : IsValidPlan (spiderProblem u) s) :
    IsValidPlan (expanded u W o) (graft u b s) ∧ HasSupport (graft u b s) (core A u) ∧
    COut (expanded u W o) (graft u b s) = COut (spiderProblem u) s +
      (hubOffset u (Fintype.card A) : ℚ) := by
  simpa only [hubOffset, Nat.cast_mul] using
    lift_exact (cardLaw u W o (expanded_tree u W o hw)) hb hs

/-- The gap for a missing core is strict even at the optimum of a NO instance. -/
theorem optimum_offset (hw : W.IsTree) {z : ℚ} (hz : IsOptimumValue (spiderProblem u) z) :
    IsOptimumValue (expanded u W o) (z + (hubOffset u (Fintype.card A) : ℚ)) ∧
    ∀ t, IsOptimalPlan (expanded u W o) t → HasSupport t (core A u) := by
  obtain ⟨b, hb⟩ := exists_on (core_connected u W o hw)
  obtain ⟨s, hs, rfl⟩ := hz.1
  obtain ⟨hg, _, he⟩ := replace_port u W o hw hb hs
  refine ⟨⟨⟨_, hg, he⟩, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s', _, hs', h⟩ := hub_projection u W o hw ht
    split at h <;> linarith only [h, hz.2 s' hs']
  · intro t ht
    obtain ⟨s', _, hs', h⟩ := hub_projection u W o hw ht.1
    by_contra hn
    rw [ite_eq_right hn] at h
    linarith only [h, hz.2 s' hs', ht.2 _ hg, he]

theorem hub_gap (hw : W.IsTree) :
    Gap u.Has3Partition (expanded u W o) (hubD u (Fintype.card A)) := by
  obtain ⟨b, hb⟩ := exists_on (core_connected u W o hw)
  have gap := spider_gap u
  refine ⟨?_, ?_, ?_, fun _ => le_max_left _ _⟩
  · obtain ⟨s, hs⟩ := gap.feasible
    exact ⟨_, (replace_port u W o hw hb hs).1⟩
  · intro h
    obtain ⟨s, hs, hc⟩ := gap.yes h
    obtain ⟨ht, _, he⟩ := replace_port u W o hw hb hs
    refine ⟨_, ht, ?_⟩
    rw [he, hubD, Nat.cast_add]
    linarith only [hc]
  · intro h t ht
    obtain ⟨s, _, hs, hc⟩ := hub_projection u W o hw ht
    rw [hubD, Nat.cast_add]
    split at hc <;> linarith only [hc, gap.no h s hs]

/-- The transfer uses the same separation, decision and approximation contracts
as `StrongHardnessComplete.theorem_3_2`. -/
theorem hub_reduction (hw : W.IsTree) :
    StrongReduction u.Has3Partition (expanded u W o) (hubD u (Fintype.card A))
      (hubBound (Fintype.card A) u.k u.B) := by
  have hacc := hub_accuracy u (Fintype.card A)
  have hc := cap_control hacc
  have hgap := hub_gap u W o hw
  exact ⟨expanded_tree u W o hw, hub_size u, ⟨hubFactors u W o _ (hub_bound_base ..)⟩,
    hc.1, hc.2, hgap, hgap.decision, hgap.approximation_decides hacc⟩

/-- The known core is present in every strictly passing plan, not just in
a selected lift of the YES certificate. -/
theorem passing_has_core (hw : W.IsTree) {t : JoinTree (HubV A u)}
    (ht : IsValidPlan (expanded u W o) t)
    (hc : COut (expanded u W o) t < cap (hubD u (Fintype.card A))) :
    HasSupport t (core A u) := by
  obtain ⟨s, _, hs, hl⟩ := hub_projection u W o hw ht
  by_contra hn
  rw [ite_eq_right hn] at hl
  rw [hub_cap, spiderCap, cap] at hc
  linarith only [hl, hc, spider_floor u hs]

theorem passing_unique_seed {P : TreeProperty} (hw : LeastWitness P W) (hn : ¬EdgeCase P)
    {t : JoinTree (HubV A u)} (ht : IsValidPlan (expanded u W o) t)
    (hc : COut (expanded u W o) t < cap (hubD u (Fintype.card A))) :
    ∃ s, s.leafSet = core A u ∧ IsSeed (expanded u W o) P t s ∧
      ∀ w, IsSeed (expanded u W o) P t w → w = s :=
  core_unique_seed u W o hw hn ht (passing_has_core u W o hw.tree ht hc)

end
end JoinOrder.CherryUniqueness

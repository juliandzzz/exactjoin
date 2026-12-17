import JoinOrder.QueryGraph

/-!
# Width in the distinct-edge model and an unbounded gap on the four-path

Each graph edge is its own attribute. Every interface attribute has just one
endpoint inside a support, so its minimum cover consists of exactly the inside
boundary vertices. This is not a count of the *edges* leaving the support.
-/

namespace JoinOrder.WidthOne

section Width

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- Jiang et al.'s interface-cover width for undirected distinct-key graphs. -/
def nodeWidth (S : Finset V) : ℕ :=
  (S.filter fun v => ∃ u, u ∉ S ∧ adj v u).card

def planWidth : JoinTree V → ℕ
  | .leaf v => nodeWidth adj {v}
  | .join l r => max (nodeWidth adj (l.leafSet ∪ r.leafSet)) (max (planWidth l) (planWidth r))

end Width

namespace PathFour

/-- Number the path vertices `0,1,2,3`. -/
def adj (i j : Fin 4) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

instance : DecidableRel adj := fun i j => by unfold adj; infer_instance

/-- Inner vertices have base `L`, outer vertices base `1`. The middle edge
has factor `1 / L²`; both outer factors are `1`. -/
def problem (L : Rat) : Problem (Fin 4) where
  Adj := adj
  card S := if 1 ∈ S ↔ 2 ∈ S then 1 else L

theorem factorization {L : Rat} (hL : 1 ≤ L) (S : Finset (Fin 4)) :
    (problem L).card S = (if 1 ∈ S then L else 1) * (if 2 ∈ S then L else 1) *
      (if 1 ∈ S ∧ 2 ∈ S then 1 / L ^ 2 else 1) := by
  have hp : L ≠ 0 := by linarith
  by_cases h₁ : 1 ∈ S <;> by_cases h₂ : 2 ∈ S <;> simp [problem, h₁, h₂]
  rw [← pow_two, mul_inv_cancel₀ (pow_ne_zero 2 hp)]

private theorem card_ge_one {L : Rat} (hL : 1 ≤ L) (S : Finset (Fin 4)) :
    1 ≤ (problem L).card S := by
  simp only [problem]
  split
  · exact le_rfl
  · exact hL

/-- Each merge costs at least one, and any nonleaf subtree contains a cherry.
The bonus is a lower bound on the extra cost of that cherry. -/
private theorem lower {L bonus : Rat} (hL : 1 ≤ L) (hb : 0 ≤ bonus) {w : ℕ}
    (hpair : ∀ S, nodeWidth adj S ≤ w → S.card = 2 → 1 + bonus ≤ (problem L).card S)
    (t : JoinTree (Fin 4)) (ht : t.leaves.Nodup) (hw : planWidth adj t ≤ w) :
    (t.leafSet.card : Rat) - 1 + (if 2 ≤ t.leafSet.card then bonus else 0) ≤ COut (problem L) t := by
  induction t with
  | leaf => simp
  | join l r ihl ihr =>
    rw [planWidth, max_le_iff, max_le_iff] at hw
    have h := List.nodup_append.mp ht
    specialize ihl h.1 hw.2.1
    specialize ihr h.2.1 hw.2.2
    have hl := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty l)
    have hr := Finset.card_pos.mpr (QueryGraph.leafSet_nonempty r)
    have hc := Finset.card_union_of_disjoint (children_leafSets_disjoint l r ht)
    have hone := card_ge_one hL (l.leafSet ∪ r.leafSet)
    rw [JoinTree.leafSet_join, COut_join, hc, Nat.cast_add, ite_eq_left (by omega)]
    by_cases h₂ : (l.leafSet ∪ r.leafSet).card = 2
    · have hcharge := hpair _ hw.1 h₂
      rw [ite_eq_right (by omega)] at ihl ihr
      linarith
    · split_ifs at ihl ihr <;> first | omega | linarith

open JoinTree

def middleFirst : JoinTree (Fin 4) := join (join (join (leaf 1) (leaf 2)) (leaf 0)) (leaf 3)
def endFirst : JoinTree (Fin 4) := join (join (join (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)

theorem middleFirst_width : planWidth adj middleFirst = 2 := by decide
theorem endFirst_width : planWidth adj endFirst = 1 := by decide

theorem middleFirst_cost (L : Rat) : COut (problem L) middleFirst = 3 := by
  norm_num [middleFirst, problem]

theorem endFirst_cost (L : Rat) : COut (problem L) endFirst = L + 2 := by
  simp [endFirst, problem]
  ring

theorem middleFirst_optimal {L : Rat} (hL : 1 ≤ L) : IsOptimalPlan (problem L) middleFirst := by
  constructor
  · simp [IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, middleFirst, problem]
    decide
  intro t ht
  have h := lower hL (le_refl 0) (w := planWidth adj t) (by
    intro S _ _; simpa using card_ge_one hL S) t ht.1.1 le_rfl
  rw [middleFirst_cost]
  norm_num [ht.1.2] at h
  exact h

theorem endFirst_optimal {L : Rat} (hL : 1 ≤ L) :
    IsValidPlan (problem L) endFirst ∧ ∀ t, IsValidPlan (problem L) t → planWidth adj t ≤ 1 →
      COut (problem L) endFirst ≤ COut (problem L) t := by
  constructor
  · simp [IsValidPlan, IsFullPlan, NoCrossProducts, HasCrossingEdge, CrossAdj, endFirst, problem]
    decide
  intro t ht hw
  have boundary : ∀ S : Finset (Fin 4), nodeWidth adj S ≤ 1 → S.card = 2 → ¬(1 ∈ S ↔ 2 ∈ S) := by
    decide
  have h := lower hL (sub_nonneg.mpr hL) (w := 1) (by
    intro S hw hc; simp [problem, boundary S hw hc]) t ht.1.1 hw
  rw [endFirst_cost]
  norm_num [ht.1.2] at h
  linarith

theorem strict_gap {L : Rat} (hL : 1 < L) {t : JoinTree (Fin 4)}
    (ht : IsValidPlan (problem L) t) (hw : planWidth adj t ≤ 1) :
    COut (problem L) middleFirst < COut (problem L) t := by
  apply lt_of_lt_of_le _ ((endFirst_optimal hL.le).2 t ht hw)
  rw [middleFirst_cost, endFirst_cost]
  linarith

/-- No constant approximation ratio for width one, even for this fixed graph. -/
theorem unbounded_gap (ratio : Rat) :
    ∃ L : Rat, 1 < L ∧ IsOptimalPlan (problem L) middleFirst ∧
      ∀ t, IsValidPlan (problem L) t → planWidth adj t ≤ 1 →
        ratio * COut (problem L) middleFirst < COut (problem L) t := by
  let L := max 2 (3 * ratio)
  have h : 1 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨L, h, middleFirst_optimal h.le, ?_⟩
  intro t ht hw
  apply lt_of_lt_of_le _ ((endFirst_optimal h.le).2 t ht hw)
  rw [middleFirst_cost, endFirst_cost]
  linarith [show 3 * ratio ≤ L from le_max_right _ _]

end PathFour
end JoinOrder.WidthOne

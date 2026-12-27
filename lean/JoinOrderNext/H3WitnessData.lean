import JoinOrder.XPComplete
import JoinOrderNext.TreeClsHardMask

/-! # The ten-vertex, three-arm instance

Vertex zero is the hub. Each anchor (1, 4, 7) has a seed tip and an optional
tip, in that order. The only bit masks on supports below are the generic
`FinMask.mask` of `Finset (Fin 10)`; the three *choices* are separate booleans.
-/

namespace JoinOrder.H3.Witness

open Finset QueryGraph TreeClsHard.FinMask
open scoped Classical
noncomputable section

abbrev Node := Fin 10
abbrev Bits := Bool × Bool × Bool

def parent (v : Node) : Node := [0, 0, 1, 1, 0, 4, 4, 0, 7, 7][v.val]'v.isLt

def base (v : Node) : ℕ :=
  [1920, 10^6, 1, 1, 10^6, 1, 1, 10^6, 1, 1][v.val]'v.isLt

/-- Factor at a nonzero vertex is on its edge to its parent. Vertex 0 has no edge. -/
def factor (v : Node) : ℚ :=
  [1, 1/2272, 142/10^6, 1/2, 1/144, 24/10^6, 1/2, 1/25, 10/10^6, 1/2][v.val]'v.isLt

def charge (m : ℕ) : ℚ :=
  ((List.finRange 10).map fun v => if m.testBit v.val then (base v : ℚ) else 1).prod *
  ((List.finRange 10).map fun v =>
    if v ≠ 0 ∧ m.testBit v.val ∧ m.testBit (parent v).val then factor v else 1).prod

def problem : Problem Node where
  Adj x y := x ≠ 0 ∧ parent x = y
  card s := charge (mask s)

instance : DecidableRel problem.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ 0 ∧ parent x = y))

theorem factorization (s : Finset Node) :
    problem.card s = (∏ v ∈ s, (base v : ℚ)) *
      ∏ v ∈ s.filter (fun v => v ≠ 0 ∧ parent v ∈ s), factor v := by
  change charge (mask s) = _
  unfold charge
  rw [← List.prod_toFinset _ (List.nodup_finRange _),
    ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  simp only [at_mask, ← prod_filter, filter_mem_eq_inter, univ_inter]
  congr 2
  ext; simp [and_left_comm]

theorem primitives : (∀ v, 0 < base v) ∧ (∀ v, v ≠ 0 → 0 < factor v ∧ factor v < 1) := by
  decide +kernel

theorem nonneg (s : Finset Node) : 0 ≤ problem.card s := by
  rw [factorization]
  refine mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (prod_nonneg ?_)
  exact fun v hv => (primitives.2 v (mem_filter.mp hv).2.1).1.le

/-- Attach the optional tip before hub contact precisely for the true bits. -/
private def arm (v : Node) (b : Bool) : JoinTree Node :=
  let seed := JoinTree.join (.leaf v) (.leaf (v + 1))
  if b then .join seed (.leaf (v + 2)) else seed

/-- Same delivery order for all assignments; deferred tips follow all deliveries. -/
def plan (z : Bits) : JoinTree Node :=
  let deliveries := JoinTree.appendSpine (.leaf 0) [arm 1 z.1, arm 4 z.2.1, arm 7 z.2.2]
  deliveries.caterpillar ((if z.1 then [] else [3]) ++ (if z.2.1 then [] else [6]) ++
    (if z.2.2 then [] else [9]))

/-- Record a private option at the subtree containing exactly that arm. -/
def mergeBits (m : ℕ) (x y : Bits) : Bits :=
  (x.1 || y.1 || m == mask ({1, 2, 3} : Finset Node),
   x.2.1 || y.2.1 || m == mask ({4, 5, 6} : Finset Node),
   x.2.2 || y.2.2 || m == mask ({7, 8, 9} : Finset Node))

def choices : JoinTree Node → Bits
  | .leaf _ => (false, false, false)
  | .join l r => mergeBits (mask (l.join r).leafSet) (choices l) (choices r)

/-- Lexicographic order, with the arm at 1 as the most significant bit. -/
def price : Bits → ℚ
  | (false, false, false) => 331
  | (false, false, true)  => 328
  | (false, true,  false) => 325
  | (false, true,  true)  => 326
  | (true,  false, false) => 324
  | (true,  false, true)  => 325
  | (true,  true,  false) => 327
  | (true,  true,  true)  => 330

local instance (t : JoinTree Node) : Decidable (IsValidPlan problem t) := validDecidable problem t

theorem replay : ∀ z, IsValidPlan problem (plan z) ∧ choices (plan z) = z ∧
    (cherries (plan z)).length = 3 ∧ COut problem (plan z) = price z ∧ price z < 332 := by
  decide +kernel

abbrev graph := queryGraph problem

theorem tree : graph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · have ht := (replay (false, false, false)).1
    have hc := connected_support ht.1.1 ht.2
    exact hc.map ⟨Subtype.val, fun {_ _} h => h⟩ (by
      intro x; exact ⟨⟨x, by simp [ht.1.2]⟩, rfl⟩)
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem subcubic : ∀ v, graph.degree v ≤ 3 := by
  have degree (v : Node) : graph.degree v = (univ.filter (graph.Adj v)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext; simp
  simp only [degree]
  decide +kernel

def seeds : Finset (Finset Node) := {{1, 2}, {4, 5}, {7, 8}}

theorem startup : problem.card univ = 1 ∧ (∑ e ∈ seeds, problem.card e) = 176 ∧
    ∀ x y, graph.Adj x y → (problem.card {x, y} < 331 ↔ ({x, y} : Finset Node) ∈ seeds) := by
  decide +kernel

open XPComplete in
theorem budget : hD problem 332 = 3 := by
  apply le_antisymm
  · rcases hD_attained problem 332 with h | ⟨M, hM⟩
    · exact h.le.trans (Nat.zero_le _)
    obtain ⟨hs, hm, _⟩ := mem_affordableAt.mp hM
    have cover : CoverOn graph univ {1, 4, 7} := by
      unfold CoverOn
      decide +kernel
    rw [← hs]
    exact (hm.card_le_cover cover).trans (by decide)
  · apply le_hD nonneg (M := seeds)
    rw [affordableAt, mem_filter, mem_powersetCard]
    decide +kernel

end
end JoinOrder.H3.Witness

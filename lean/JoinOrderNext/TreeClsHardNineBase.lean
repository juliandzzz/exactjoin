import JoinOrderNext.TreeClsHardMask
import JoinOrderNext.TreeClsGraphDefs

/-! Exact dyadic costs for the nine-vertex three-core-leaf instance. -/

namespace JoinOrder.TreeClsHard.Nine

open QueryGraph FinMask

abbrev V := Fin 9

/-- The first entry is unused: 0 has no incoming edge. -/
def parent : V → V := fun v => [0, 0, 1, 1, 0, 1, 2, 3, 0][v.val]'v.isLt
def base : V → ℕ := fun v => [1, 8, 8, 1, 4, 8, 4, 1, 2][v.val]'v.isLt
def denom : V → ℕ := fun v => [1, 16, 1, 2, 4, 8, 16, 2, 16][v.val]'v.isLt

theorem mask_lt (s : Finset V) : mask s < 512 := by
  suffices ∀ l, encode l < 2 ^ 9 from this _
  intro l
  induction l with
  | nil => decide
  | cons a l ih =>
    change bit a ||| encode l < 2 ^ 9
    exact Nat.or_lt_two_pow ((show ∀ v : V, bit v < 2 ^ 9 by decide) a) ih

def numerator (m : ℕ) : ℕ :=
  ((List.finRange 9).map fun v => if m.testBit v.val then base v else 1).prod

def denominator (m : ℕ) : ℕ :=
  ((List.finRange 9).map fun v =>
    if m.testBit v.val && m.testBit (parent v).val then denom v else 1).prod

/-- Directed child-to-parent arcs; `CrossAdj` makes them undirected.
The unused loop at 0 contributes the factor 1. -/
def problem : Problem V where
  Adj x y := x ≠ 0 ∧ parent x = y
  card s := (numerator (mask s) : ℚ) / denominator (mask s)

instance : DecidableRel problem.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ 0 ∧ parent x = y))

/-- Vertex bases and internal-edge factors on the original finset. The root
contributes denominator one, whether or not its parent test is included. -/
theorem card_factorization (s : Finset V) :
    problem.card s = (↑(∏ v ∈ s, base v) : ℚ) /
      ↑(∏ v ∈ s.filter (fun v => parent v ∈ s), denom v) := by
  have b : numerator (mask s) = ∏ v ∈ s, base v := by
    unfold numerator
    rw [← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    simp only [at_mask, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have f : denominator (mask s) = ∏ v ∈ s.filter (fun v => parent v ∈ s), denom v := by
    unfold denominator
    rw [← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    simp only [Bool.and_eq_true, at_mask, ← Finset.prod_filter]
    congr 1
    ext; simp
  simp only [problem, b, f]

def charge (m : ℕ) : ℕ := 64 * numerator m / denominator m

set_option maxHeartbeats 2000000 in
private theorem exactCharges : ∀ i : Fin 512,
    0 < denominator i ∧ charge i * denominator i = 64 * numerator i := by
  decide +kernel

theorem charge_eq (s : Finset V) : (charge (mask s) : ℚ) = 64 * problem.card s := by
  obtain ⟨hp,he⟩ := exactCharges ⟨mask s,mask_lt s⟩
  change 0 < denominator (mask s) at hp
  change charge (mask s) * denominator (mask s) = 64 * numerator (mask s) at he
  unfold problem
  dsimp
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hp.ne')]
  exact_mod_cast he

/-- Scores in units of 1/64. A join contributes a cherry only at two leaves. -/
structure Score where
  h : ℕ
  c : ℕ
  deriving DecidableEq

def Score.plus (x y : Score) : Score := ⟨x.h + y.h, x.c + y.c⟩

def single (m : ℕ) : Bool := m &&& (m - 1) == 0

def merge (m n : ℕ) : Score :=
  ⟨if single m && single n then 1 else 0, charge (m ||| n)⟩

def covers (xs : List Score) (x : Score) : Bool :=
  xs.any fun y => y.h == x.h && decide (y.c ≤ x.c)

theorem covers_iff {xs : List Score} {x : Score} :
    covers xs x = true ↔ ∃ y ∈ xs, y.h = x.h ∧ y.c ≤ x.c := by
  simp [covers]

local instance (t : JoinTree V) : Decidable (IsValidPlan problem t) := validDecidable problem t

open JoinTree in
def witness : JoinTree V :=
  join (join (leaf 6) (leaf 2))
    (join (leaf 4) (join (join (leaf 7) (leaf 3))
      (join (join (leaf 5) (leaf 1)) (join (leaf 8) (leaf 0)))))

open JoinTree in
def optimum : JoinTree V :=
  caterpillar (leaf 0) [8, 1, 3, 7, 4, 5, 2, 6]

open JoinTree in
def mtWitness : JoinTree V :=
  join (join (leaf 6) (leaf 2)) (join (join (leaf 7) (leaf 3))
    (join (leaf 4) (join (join (leaf 5) (leaf 1)) (join (leaf 8) (leaf 0)))))

theorem witness_facts : IsValidPlan problem witness ∧ (cherries witness).length = 4 ∧
    COut problem witness = 43 / 4 ∧ COut problem witness = 688 / 64 := by
  decide +kernel

theorem optimum_facts : IsValidPlan problem optimum ∧ (cherries optimum).length = 1 ∧
    COut problem optimum = 27 / 64 := by
  decide +kernel

theorem mtWitness_facts : IsValidPlan problem mtWitness ∧ (cherries mtWitness).length = 4 ∧
    COut problem mtWitness = 691 / 64 := by
  decide +kernel

abbrev graph := queryGraph problem

instance : DecidableRel graph.Adj := by
  intro x y; unfold graph queryGraph CrossAdj; dsimp; infer_instance

theorem graph_tree : graph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · have hc := connected_support witness_facts.1.1.1 witness_facts.1.2
    exact hc.map ⟨Subtype.val, fun {_ _} h => h⟩ (by
      intro x; exact ⟨⟨x, by simp [witness_facts.1.1.2]⟩, rfl⟩)
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide +kernel

private theorem degEq {α : Type} [Fintype α] (g : SimpleGraph α) (v : α)
    (f : Fintype (g.neighborSet v)) [DecidableRel g.Adj] :
    @SimpleGraph.degree α g v f = (Finset.univ.filter (g.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]

open TreeClsGraph in
theorem core_vertices : coreVerts graph = {0, 1, 2, 3} := by
  unfold coreVerts
  rw [ite_eq_right (by decide)]
  refine Eq.trans (b := Finset.univ.filter fun v =>
    2 ≤ (Finset.univ.filter (graph.Adj v)).card) ?_ (by decide +kernel)
  apply Finset.filter_congr
  intro v _
  exact iff_of_eq (congrArg (fun n => 2 ≤ n) (degEq graph v _))

open TreeClsGraph in
theorem core_leaves : coreLeafCount graph = 3 := by
  unfold coreLeafCount coreGraph Core
  rw [core_vertices]
  let g := graph.induce (↑({0, 1, 2, 3} : Finset V) : Set V)
  refine Eq.trans (b := (Finset.univ.filter fun v =>
    (Finset.univ.filter (g.Adj v)).card = 1).card) ?_ ?_
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro v _
    exact iff_of_eq (congrArg (fun n => n = 1) (degEq g v _))
  · unfold g
    decide +kernel

end JoinOrder.TreeClsHard.Nine

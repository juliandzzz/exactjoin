import JoinOrderNext.CostCycle
import JoinOrderNext.CostDiagonal
import JoinOrderNext.CostNormalize
import JoinOrderNext.CostSpine
import JoinOrderNext.CostTests
import JoinOrderNext.CostTriangle

/-!
# Gauge classification for the root-inclusive output objective

`general_classification` and `tree_classification` characterize equality of the
*sets* of minimizing plans on two small shapes. Their converses give full weak
order preservation on *every* finite query in the respective domain. `cap = true`
restricts edge selectivities to `(0,1]`; `cap = false` allows any positive value.

`nodeGauge_cost` applies even to non-factorized cardinality tables. The formula
identified by tests, by contrast, is only forced on `ValidTriple`. `cycle_capped`
and `cycle_extension_mul` identify the edge charges invisible to one fixed cycle.
`homogeneousCost_asi` shows why a static kink can preserve spine interchange
without preserving the optimum (`kinkPath_witness`).
-/

namespace JoinOrder.CostEquivalence

open QueryGraph
noncomputable section

variable {cap : Bool} {c : LocalCost} {R : Type*} [Fintype R] [DecidableEq R]

theorem NodeForm.tests (h : NodeForm cap c) {n : ℕ} (E : Finset (Finset (Fin n))) :
    Tests cap c E := fun q _ => (h.ranking q.admissible).sameOpt

theorem TreeForm.tests (h : TreeForm cap c) {n : ℕ} {E : Finset (Finset (Fin n))}
    (he : E.card + 1 = n) : Tests cap c E := by
  intro q hq
  exact (h.ranking q (q.inventory (by rw [hq, Fintype.card_fin, he]))).sameOpt

/-- C. Triangles force input separation; four-path ties calibrate the remaining
output price. One strict triangle excludes zero and negative slopes. -/
theorem general_classification (hs : SymmetricCost c) :
    Tests cap c triangle ∧ Tests cap c path₄ ↔ NodeForm cap c := by
  constructor
  · rintro ⟨h₃, h₄⟩
    exact triangle_classification hs (triangleTie_of_tests hs h₃) (outsideTie_of_tests hs h₄)
      (triangle_strict h₃)
  · exact fun h => ⟨h.tests _, h.tests _⟩

/-- D. No star or cycle tests are required on trees. The first normalization
already suffices: equal-multiplier rotations propagate it above multiplier one. -/
theorem tree_classification (hs : SymmetricCost c) :
    Tests cap c path₃ ∧ Tests cap c path₄ ↔ TreeForm cap c := by
  constructor
  · rintro ⟨h₃, h₄⟩
    have hr := rotation_of_tests hs h₃
    have ht := outsideTie_of_tests hs h₄
    obtain ⟨P, E, hn⟩ := normalize_of_constantDiff hs (fun _ _ hp => hp) (constantDiff_small ht)
    obtain ⟨a, d, ha, hc⟩ := normalized_affine (hs.normalize P E) (hr.normalize P E)
      (ht.normalize P E) hn
    refine ⟨a, fun x => P x + d, E, ha, fun x y z hv => ?_⟩
    have h := hc x y z hv
    unfold normalize gauge at h
    linarith
  · exact fun h => ⟨h.tests (by decide), h.tests (by decide)⟩

theorem general_ranking (hs : SymmetricCost c) (h₃ : Tests cap c triangle)
    (h₄ : Tests cap c path₄) {p : Problem R} (hv : Admissible cap p) : SameRanking c p :=
  ((general_classification hs).mp ⟨h₃, h₄⟩).ranking hv

theorem tree_ranking (hs : SymmetricCost c) (h₃ : Tests cap c path₃) (h₄ : Tests cap c path₄)
    (q : FactorizedProblem cap R) (ht : TreeInventory q.problem q.E) : SameRanking c q.problem :=
  ((tree_classification hs).mp ⟨h₃, h₄⟩).ranking q ht

/-- The optimal-set tests and full ranking preservation have exactly the same strength. -/
theorem general_cutoff (hs : SymmetricCost c) :
    Tests cap c triangle ∧ Tests cap c path₄ ↔
      ∀ (n : ℕ) (q : FactorizedProblem cap (Fin n)), SameRanking c q.problem := by
  constructor
  · exact fun h _ q => general_ranking hs h.1 h.2 q.admissible
  · exact fun h => ⟨fun q _ => (h 3 q).sameOpt, fun q _ => (h 4 q).sameOpt⟩

theorem tree_cutoff (hs : SymmetricCost c) :
    Tests cap c path₃ ∧ Tests cap c path₄ ↔
      ∀ (n : ℕ) (q : FactorizedProblem cap (Fin n)), TreeInventory q.problem q.E →
        SameRanking c q.problem := by
  constructor
  · exact fun h _ q => tree_ranking hs h.1 h.2 q
  · intro h
    constructor <;> intro q hq <;> apply (h _ q (q.inventory ?_)).sameOpt <;> rw [hq] <;> decide

/-- E. Even equality on the optimal ties of just one cycle length eliminates
the edge surcharge as an independent gauge on the entire capped domain. -/
theorem cycle_classification {k : ℕ} {Ψ : ℚ → ℝ} :
    CycleTies k Ψ ↔ NodeForm true (edgeCharge Ψ) := by
  constructor
  · intro h
    obtain ⟨P, hp⟩ := cycle_nodePotential h
    refine ⟨1, P, one_pos, fun x y z hv => ?_⟩
    rw [hp x y z hv]
    ring
  · exact fun h => cycleTies_of_tests (h.tests _)

/-- Positive tests cannot constrain a charge at output zero. On a table with
one zero-cost cherry, replacing zero by two reverses a strict comparison. -/
theorem tests_do_not_constrain_zero (cap : Bool) :
    ∃ (c : LocalCost) (p : Problem (Fin 3)), SymmetricCost c ∧
      Tests cap c triangle ∧ Tests cap c path₄ ∧ ¬ SameRanking c p := by
  let c : LocalCost := fun _ _ z => if z = 0 then 2 else z
  let p : Problem (Fin 3) := { Adj := (· ≠ ·), card := fun S => if S = {0, 1} then 0 else 1 }
  have h : NodeForm cap c := by
    refine ⟨1, fun _ => 0, one_pos, fun x y z hv => ?_⟩
    simp [c, hv.2.2.1.ne']
  refine ⟨c, p, fun _ _ _ => rfl, h.tests _, h.tests _, fun hr => ?_⟩
  have hv : IsValidPlan p left₃ ∧ IsValidPlan p right₃ := by
    simp only [IsValidPlan, IsFullPlan, left₃, right₃, NoCrossProducts, HasCrossingEdge, CrossAdj, p]
    decide
  have hcost := hr left₃ right₃ hv.1 hv.2
  simp +decide [p, c, left₃, right₃, planCost] at hcost

end
end JoinOrder.CostEquivalence

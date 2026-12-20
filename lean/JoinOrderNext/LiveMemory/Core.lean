import JoinOrder.Model

/-! Peak memory of a depth-first contraction, without overwrite or spill.
Singleton inputs use the same visible cardinality function as internal outputs. -/

namespace JoinOrder

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Minimize over the two child evaluation orders at every join. -/
def LiveMem (p : Problem R) : JoinTree R → ℚ
  | .leaf v => p.card {v}
  | .join l r =>
    let x := p.card l.leafSet
    let y := p.card r.leafSet
    let z := p.card (l.leafSet ∪ r.leafSet)
    max (x + y + z) (min (max (LiveMem p l) (x + LiveMem p r))
      (max (LiveMem p r) (y + LiveMem p l)))

theorem LiveMem_swap (p : Problem R) (l r : JoinTree R) :
    LiveMem p (.join l r) = LiveMem p (.join r l) := by
  simp only [LiveMem, add_comm (p.card l.leafSet) (p.card r.leafSet),
    Finset.union_comm l.leafSet r.leafSet, min_comm]

theorem LiveMem_left_le (p : Problem R) (hn : ∀ X, 0 ≤ p.card X) (l r : JoinTree R) :
    LiveMem p l ≤ LiveMem p (.join l r) := by
  rw [LiveMem]
  exact le_max_of_le_right (le_min (le_max_left ..)
    (le_max_of_le_right (le_add_of_nonneg_left (hn _))))

theorem LiveMem_right_le (p : Problem R) (hn : ∀ X, 0 ≤ p.card X) (l r : JoinTree R) :
    LiveMem p r ≤ LiveMem p (.join l r) := by
  rw [LiveMem_swap]
  exact LiveMem_left_le p hn _ _

theorem LiveMem_join_leaf (p : Problem R) (hn : ∀ X, 0 ≤ p.card X) (t : JoinTree R) (i : R) :
    LiveMem p (.join t (.leaf i)) =
      max (LiveMem p t) (p.card t.leafSet + p.card {i} + p.card (t.leafSet ∪ {i})) := by
  apply le_antisymm
  · simp only [LiveMem, JoinTree.leafSet_leaf]
    exact max_le (le_max_right ..) (min_le_of_left_le
      (max_le (le_max_left ..) (le_max_of_le_right (le_add_of_nonneg_right (hn _)))))
  · refine max_le (LiveMem_left_le p hn _ _) ?_
    simp only [LiveMem, JoinTree.leafSet_leaf]
    exact le_max_left ..

end JoinOrder

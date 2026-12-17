import JoinOrderNext.CostBasic

/-!
# Exhaustive output bounds on small join trees

A three-leaf plan pays for an edge and the root. A four-leaf plan has either two
disjoint cherries, or a cherry extended by a second edge to a three-leaf subtree.
These statements use no assumptions about cardinalities of disconnected supports.
-/

namespace JoinOrder.CostEquivalence.SmallPlans

open QueryGraph JoinTree
noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R] {cap : Bool}
  {q : FactorizedProblem cap R} {S : Finset R} {t : JoinTree R}

/-- Orient the split by support size; only the reference cost needs to be invariant. -/
private theorem split {p : Problem R} (ht : On p S t) (hn : 2 ≤ S.card) :
    ∃ l r : JoinTree R, On p l.leafSet l ∧ On p r.leafSet r ∧
      Legal p S l.leafSet r.leafSet ∧ l.leafSet.card ≤ r.leafSet.card ∧
      COut p t = p.card S + (COut p l + COut p r) := by
  cases t with
  | leaf i => simp [← ht.1] at hn
  | join l r =>
    obtain ⟨hl, hr, h⟩ := joinChildren ht
    rcases le_total l.leafSet.card r.leafSet.card with hle | hle
    · exact ⟨l, r, hl, hr, h, hle, by rw [COut_join, h.1, add_assoc]⟩
    · refine ⟨r, l, hr, hl, ?_, hle, by rw [COut_join, h.1, add_assoc, add_comm (COut p l)]⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := h.2.2.1
      exact ⟨(Finset.union_comm _ _).trans h.1, h.2.1.symm, ⟨y, hy, x, hx, hxy.symm⟩,
        ⟨r, hr⟩, ⟨l, hl⟩⟩

private theorem pair (ht : On q.problem S t) (hn : S.card = 2) :
    S ∈ q.E ∧ COut q.problem t = q.problem.card S := by
  obtain ⟨l, r, hl, hr, h, _, hc⟩ := split ht hn.ge
  obtain ⟨_, _, _⟩ := legalCard h
  obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
  obtain ⟨y, rfl⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
  have hxy := h.2.2.1
  simp only [HasCrossingEdge, leafSet_leaf, Finset.mem_singleton, exists_eq_left] at hxy
  refine ⟨?_, by simpa using hc⟩
  rw [← h.1, leafSet_leaf, leafSet_leaf, Finset.singleton_union]
  exact q.crossing_mem hxy

private theorem triple (ht : On q.problem S t) (hn : S.card = 3) :
    ∃ e ∈ q.E, ∃ f ∈ q.E, e ∪ f = S ∧
      COut q.problem t = q.problem.card S + q.problem.card e := by
  obtain ⟨l, r, hl, hr, h, hle, hc⟩ := split ht (by omega)
  obtain ⟨_, _, _⟩ := legalCard h
  obtain ⟨he, hcost⟩ := pair hr (by omega)
  obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
  obtain ⟨z, hz, y, hy, hzy⟩ := h.2.2.1
  rw [leafSet_leaf, Finset.mem_singleton] at hz
  subst z
  refine ⟨r.leafSet, he, {x, y}, q.crossing_mem hzy, ?_, by simpa [hcost] using hc⟩
  rw [← h.1, leafSet_leaf, Finset.singleton_union, Finset.union_comm, Finset.insert_union,
    Finset.singleton_union, Finset.insert_eq_of_mem hy]

/-- The smallest edge output gives a lower bound for every three-leaf plan. -/
theorem lower_three {a : ℚ} (hn : S.card = 3) (ha : ∀ e ∈ q.E, a ≤ q.problem.card e) :
    Lower q.problem S (q.problem.card S + a) := by
  intro t ht
  obtain ⟨e, he, _, _, _, hc⟩ := triple ht hn
  rw [hc]
  exact add_le_add_right (ha e he) _

/-- Check only ordered pairs of edges, distinguishing overlapping from disjoint pairs. -/
theorem lower_four {a : ℚ} (hn : S.card = 4)
    (hchain : ∀ e ∈ q.E, ∀ f ∈ q.E, (e ∪ f).card = 3 →
      a ≤ q.problem.card e + q.problem.card (e ∪ f))
    (hbushy : ∀ e ∈ q.E, ∀ f ∈ q.E, (e ∪ f).card = 4 →
      a ≤ q.problem.card e + q.problem.card f) :
    Lower q.problem S (q.problem.card S + a) := by
  intro t ht
  obtain ⟨l, r, hl, hr, h, hle, hc⟩ := split ht (by omega)
  obtain ⟨_, _, _⟩ := legalCard h
  rw [hc]
  apply add_le_add_right
  by_cases htwo : l.leafSet.card = 2
  · obtain ⟨he, heq⟩ := pair hl htwo
    obtain ⟨hf, hfq⟩ := pair hr (by omega)
    rw [heq, hfq]
    exact hbushy _ he _ hf (by rw [h.1, hn])
  · have hthree : r.leafSet.card = 3 := by omega
    obtain ⟨e, he, f, hf, hef, hc₃⟩ := triple hr hthree
    obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
    rw [COut_leaf, zero_add, hc₃, add_comm, ← hef]
    exact hchain _ he _ hf (by rw [hef, hthree])

end
end JoinOrder.CostEquivalence.SmallPlans

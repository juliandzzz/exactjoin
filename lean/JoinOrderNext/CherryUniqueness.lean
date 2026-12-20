import JoinOrderNext.CherryComponents
import JoinOrderNext.CherryGreedy
import JoinOrderNext.CherryOrdinary
import JoinOrderNext.CherryReduction

/-!
# Cherry uniqueness and subtree packing–hitting duality

For upward-closed isomorphism-invariant tree properties, the decisive test is
membership of the single edge (`EdgeCase`). A first occurrence counts a plan
node, not an arbitrary induced subgraph. Without a budget, the maximum number
of first occurrences is both a packing and a hitting number.
-/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {p : Problem A}

theorem packing_hitting (hg : (queryGraph p).IsTree) (P : TreeProperty) :
    maxSeedCount p P = nu p P ∧ nu p P = tau p P :=
  ⟨maxSeedCount_eq_nu hg P, nu_eq_tau hg P⟩

/-- The deletion formulation uses the actual connected components of the
graph induced by the vertices outside `X`. -/
theorem maxSeedCount_cardinality (hg : (queryGraph p).IsTree) (r : ℕ) (hr : 2 ≤ r) :
    maxSeedCount p (cardinalityProperty r hr) =
      sInf {n : ℕ | ∃ X : Finset A,
        (∀ C : ((queryGraph p).induce (↑X : Set A)ᶜ).ConnectedComponent, C.supp.ncard < r) ∧
        X.card = n} := by
  rw [maxSeedCount_eq_nu hg, nu_eq_tau hg, tau_cardinalityProperty]

def maxCherryCount (p : Problem A) : ℕ :=
  sSup {n : ℕ | ∃ t, IsValidPlan p t ∧ (cherries t).length = n}

theorem EdgeCase.maximum {P : TreeProperty} (h : EdgeCase P) (hg : (queryGraph p).IsTree) :
    maxCherryCount p = maxSeedCount p P := by
  unfold maxCherryCount maxSeedCount
  congr 1
  ext n
  exact exists_congr fun t => and_congr_right fun ht => by rw [h.seedCount_eq_cherries hg ht]

theorem maxCherryCount_lower (u : ThreePartitionInstance) (W : SimpleGraph A) (o : A)
    (hw : W.IsTree) : u.n ^ 2 ≤ maxCherryCount (expanded u W o) := by
  obtain ⟨b, hb⟩ := exists_on (core_connected u W o hw)
  obtain ⟨t, ht, _, hc⟩ := many_cherries u W o hb
  have h : EdgeCase (cardinalityProperty 2 le_rfl) := by
    change 2 ≤ Fintype.card (Fin 2)
    simp
  have hg := expanded_tree u W o hw
  rw [h.maximum hg, maxSeedCount_eq_nu hg]
  rw [← h.seedCount_eq_cherries hg ht] at hc
  exact hc.trans (seedCount_le_nu hg _ ht)

/-- The same fixed witness works on every instance; the distinguished vertex
can be chosen arbitrarily before the instance is given. -/
structure HubGuarantees (P : TreeProperty) (W : SimpleGraph A) (o : A)
    (u : ThreePartitionInstance) : Prop where
  reduction : StrongReduction u.Has3Partition (expanded u W o) (hubD u (Fintype.card A))
    (hubBound (Fintype.card A) u.k u.B)
  every_plan : ∀ t, IsValidPlan (expanded u W o) t → seedCount (expanded u W o) P t = 1
  ordinary : u.n ^ 2 ≤ maxCherryCount (expanded u W o)
  passing : ∀ t, IsValidPlan (expanded u W o) t →
    COut (expanded u W o) t < cap (hubD u (Fintype.card A)) →
    ∃ s, s.leafSet = core A u ∧ IsSeed (expanded u W o) P t s ∧
      ∀ w, IsSeed (expanded u W o) P t w → w = s

theorem hub_replacement {P : TreeProperty} (hn : ¬EdgeCase P) {W : SimpleGraph A}
    (hw : LeastWitness P W) (o : A) (u : ThreePartitionInstance) : HubGuarantees P W o u :=
  ⟨hub_reduction u W o hw.tree, fun _ => all_plans_one_seed u W o hw hn,
    maxCherryCount_lower u W o hw.tree, fun _ => passing_unique_seed u W o hw hn⟩

/-- In the first case, `EdgeCase.isSeed_iff` identifies each individual seed,
and `EdgeCase.singleSeed_caterpillar` provides the actual sequence of child
exchanges. In the second, the minimum witness is independent of `u`. -/
theorem cherry_dichotomy (P : TreeProperty) :
    (EdgeCase P ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (q : Problem V),
      (queryGraph q).IsTree →
      (∀ S, ConnectedOn q S → (Holds q P S ↔ 2 ≤ S.card)) ∧
      (∀ t, IsValidPlan q t → seedCount q P t = (cherries t).length ∧
        (∀ s, IsSeed q P t s ↔ Subtree s t ∧ ∃ a b, s = .join (.leaf a) (.leaf b)) ∧
        (seedCount q P t = 1 → ∃ a b xs,
          ChildFlips t (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs)))) ∨
    (¬EdgeCase P ∧ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (W : SimpleGraph V),
      LeastWitness P W ∧ 3 ≤ Fintype.card V ∧
      ∀ o : V, ∀ u : ThreePartitionInstance, HubGuarantees P W o u) := by
  by_cases h : EdgeCase P
  · left
    refine ⟨h, fun _ hg => ⟨fun _ => h.holds_iff hg, ?_⟩⟩
    intro t ht
    refine ⟨h.seedCount_eq_cherries hg ht, fun _ => h.isSeed_iff hg ht, ?_⟩
    intro hone
    obtain ⟨a, b, xs, _, hf, _⟩ := h.singleSeed_caterpillar hg ht hone
    exact ⟨a, b, xs, hf⟩
  · obtain ⟨V, f, W, hw⟩ := leastWitness_exists P
    exact .inr ⟨h, V, f, inferInstance, W, hw, three_le_of_not_edge h hw.tree hw.positive,
      hub_replacement h hw⟩

end
end JoinOrder.CherryUniqueness

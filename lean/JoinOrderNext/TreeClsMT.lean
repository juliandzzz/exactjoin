import JoinOrderNext.TreeClsMTPAV
import JoinOrderNext.TreeClsMTRoot
import JoinOrderNext.TreeClsMTMemo

/-!
# Bounded-core-leaf maximum touch

* `exists_rooted` represents a finite tree by parent cuts. `Rooted.problem` gives
  signed vertex-plus-edge charges or floor-free positive product cardinalities.
* `PAV.interleaving` proves the multi-chain strict-pooling theorem. The structural
  proof uses its two-sided exchange idea directly: `gap_rank` transports a lower
  rank threshold through a preparation context. `lift_touch` repeats this until
  the terminal, and `last_run` finds an intact final cone. This avoids recording
  the intermediate poolings, even in the completeness proof.
* `Generates` is the C/P grammar. The last pendant of the common tail is peeled
  one at a time; a low state can omit a newly solitary final normalization.
  `complete`, `optimal_bucket_projection`, `mt_minimum_iff` separate verbatim
  projection from the single optimum needed under a fixed tie order.
* `CoreBound.card_states`, `signed_state` and `Query.count_memo_rank` give the
  finite table bounds. `full_error` bounds each derivation before minimization.
  `multiplicative_fptas` chooses a rounded minimum and replays its exact joins.
-/

namespace JoinOrder.TreeClsMT

variable {V : Type*} [DecidableEq V] [Fintype V] {G : Rooted V} {c : ℕ}

/-- Signed exactness and exact/rounded multiplicative replay on the same rooted
tree. The signed and product models may induce different pendant orders.
The entering factor at the root is unused and can always be set to one. -/
theorem bounded_core_leaf_mt (hc : CoreBound G c) (a g b e : V → ℚ)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 < e i) {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ o, Function.Injective o ∧ Respects G (G.data false a g) o ∧
      ∀ z, MTMinimum G o (G.data false a g) z ↔ IsOptimumValue (G.problem false a g) z) ∧
    (∃ o, Function.Injective o ∧ Respects G (G.data true b e) o ∧
      (∀ z, MTMinimum G o (G.data true b e) z ↔ IsOptimumValue (G.problem true b e) z) ∧
      ∃ t D, FullDerivation G o b e t D ∧
        (∀ u E, FullDerivation G o b e u E → rounded G b e c ε D ≤ rounded G b e c ε E) ∧
        IsValidPlan (G.problem true b e) t ∧ ∀ u, IsValidPlan (G.problem true b e) u →
          COut (G.problem true b e) t ≤ (1 + ε) * COut (G.problem true b e) u) := by
  obtain ⟨o,hi,ho⟩ := exists_order G (G.data false a g)
  obtain ⟨p,hj,hp⟩ := exists_order G (G.data true b e)
  have hs : (G.data false a g).Positive := by simp [Data.Positive,Rooted.data]
  have hm : (G.data true b e).Positive := fun _ => ⟨hb,fun i => mul_pos (hb i) (he i)⟩
  exact ⟨⟨o,hi,ho,mt_minimum_iff hs ho⟩,
    ⟨p,hj,hp,mt_minimum_iff hm hp,multiplicative_fptas hc hm hp hε hε1⟩⟩

end JoinOrder.TreeClsMT

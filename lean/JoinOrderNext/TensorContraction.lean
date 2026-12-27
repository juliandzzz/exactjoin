import JoinOrderNext.TTNTree
import JoinOrderNext.TTNOrdinal
import JoinOrderNext.TTNSteiner
import JoinOrderNext.TTNProjection
import JoinOrderNext.TTNCounterexample
import JoinOrderNext.TTNSpiderHardness
import JoinOrderNext.TTNCyclic

/-!
# Exact tree tensor contraction without outer products

The tree model uses `JoinTree`; `Network.tree_iff_oriented_isTree` and
`Network.Tree.on_iff_isValidPlan` identify its graph and plan domains.
`Network.step_work`, `Network.apply_attach`, `Op.apply_seq`, `Op.rank_attach`
and `Op.swap` give the cost dictionary and exchange law. The five-tensor
`OrdinalWitness.ordinal_no_go` excludes preservation of all strict orders,
not the existence of a common minimizer.

`closed_normal_form` and `steiner_threshold` package the reductions for the
closed and open cases. `Network.Uniform.normalization`, `.projection` and
`.centroid_bounds` describe the uniform case. `binary_projection_step` is
the two-price local estimate; `CentroidWitness.centroid_counterexample`
shows why the uniform choice of centroid cannot simply be reused.

`subset_sum_spider` states the binary reduction with the original join-plan
predicate. `uniform_two_hubs` uses cyclic legality: *all* shared bonds close
at a join. Neither reduction imposes a bound on the number of cherries.
-/

namespace JoinOrder.TTN

open Finset

variable {V : Type} [DecidableEq V] {G : Network V} {X : Finset V}

/-- One optimum realizes the exact component sum and, without unit edges,
is itself a current-leaf elimination. -/
theorem closed_normal_form (ht : G.Tree X) (hc : G.Closed X) :
    ∃ t cs, G.Best t X ∧ G.UnitSplit X cs ∧
      G.work t = (cs.map G.work).sum + (G.edges.filter (fun e => G.dim e = 1)).card ∧
      (G.Nonunit → G.LeafElimination t) := by
  by_cases hn : G.Nonunit
  · obtain ⟨t, hb, hl⟩ := Network.closed_leaf_optimum ht hc hn
    obtain rfl := hb.1.2.symm
    have he : G.edges.filter (fun e => G.dim e = 1) = ∅ := by
      ext e
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun ⟨h, h₁⟩ => (show 1 < G.dim e from hn e h).ne h₁.symm
    exact ⟨t, [t], hb, .component hb (ht.scalar hc) ((hb.1.1.positive hn).no_units hb.1.1) hl,
      by simp [he], fun _ => hl⟩
  · obtain ⟨t, cs, hb, hs, hw⟩ := Network.unit_splitting ht hc
    exact ⟨t, cs, hb, hs, hw, fun h => (hn h).elim⟩

/-- The inventory and its additive bill are fixed independently of the cap. -/
theorem steiner_threshold (ht : G.Tree X) (hn : G.Nonunit) (ho : ∃ v ∈ X, 1 < G.leg v) :
    ∃ c, G.Stock X (G.retain X X) c ∧ ∀ U : ℕ,
      (∃ t, G.On t X ∧ G.work t ≤ U) ↔
      ∃ p, (G.core X).On p (G.retain X X) ∧
        (G.core X).work p + (∑ v ∈ G.retain X X, c v) ≤ U := by
  obtain ⟨_, t, p, c, hb, hp, _, hs, hw, lift⟩ := Network.steiner_trimming ht hn ho
  refine ⟨c, hs, fun U => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨p, hp.1, hw.symm.trans_le ((hb.2 u hu).trans h)⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨u, hu, _, he⟩ := lift q hq
    exact ⟨u, hu, he.trans_le h⟩

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Positive Subset Sum, on at least two arms and in the nontrivial target range.
Both decision predicates refer to unrestricted, root-inclusive binary work. -/
theorem subset_sum_spider (J : Spider.Instance I) (h : 2 ≤ Fintype.card I) :
    J.network.graph.IsTree ∧ Spider.HasDiameter J.network 4 ∧ J.network.Nonunit ∧
    J.dimensionBits + J.integerThreshold.size ≤ Spider.Instance.bitBudget J.inputBits ∧
    ((∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T) ↔
      ∃ t, IsValidPlan J.network.supportProblem t ∧ J.network.work t < J.integerThreshold) ∧
    ((∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T) ↔
      ∃ t, IsValidPlan J.network.supportProblem t ∧ J.network.work t ≤ J.integerThreshold) := by
  refine ⟨(Network.tree_iff_oriented_isTree.mp J.network_tree).2, J.diameter_four h,
    J.nonunit, J.integerOutputBits_le, ?_, ?_⟩
  · simpa only [J.network_tree.on_iff_isValidPlan] using J.integer_lt_iff.symm
  · simpa only [J.network_tree.on_iff_isValidPlan] using J.integer_le_iff.symm

/-- Product partition on the two-hub family with a genuinely nonunit common
bond. The affordable matching number is exactly two even for NO instances. -/
theorem uniform_two_hubs (D : Cyclic.Instance I) :
    2 ≤ D.d ∧ D.net.Uniform D.d ∧
    ((∃ S : Finset I, S.card = D.m ∧ (∏ i ∈ S, D.x i) = ∏ i ∈ Sᶜ, D.x i) ↔
      Cyclic.Passes D.net D.U) ∧
    IsGreatest {k | ∃ M, Cyclic.Affordable D.net D.U M ∧ M.card = k} 2 :=
  ⟨D.d_gt_one, ⟨D.d_pos, fun e _ => (D.uniform e).1⟩, D.reduction_iff, D.affordable_matching_two⟩

end JoinOrder.TTN

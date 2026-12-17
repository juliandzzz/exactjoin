import JoinOrderNext.BottleneckHardness
import JoinOrderNext.BottleneckRadius
import JoinOrderNext.BottleneckTopology
import JoinOrderNext.FixedSmoothedPhase
import JoinOrderNext.FixedSmoothedReal
import JoinOrderNext.FixedSmoothedUnary

/-! Paper C: executable structural tests on small-radius trees; X3C reductions
with exact integer and rational gaps; fixed-log-noise separation and cherry budgets.
This entrypoint combines the graph, encoding and decision results. For amplified
centers see `Unary.amplified` and `Unary.amplified_rational`; for matching thresholds
and non-collapse examples see `FixedSmoothedPhase`. -/

namespace JoinOrder.BottleneckSmoothed

open Bottleneck QueryGraph FixedSmoothedRange Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ}

/-- A single parent certificate works at every threshold and for both objectives. -/
theorem radius_two (p : Problem V) (ht : (queryGraph p).IsTree)
    (hr : (queryGraph p).radius ≤ 2) (α : V → ℤ) (β : Finset V → ℤ) :
    ∃ d : Radius.Tree V, d.Models p ∧ d.vertex = α ∧ d.edge = β ∧
      ∀ vs : List V, vs.Nodup → vs.toFinset = univ → ∀ B : ℤ,
        (d.test vs univ B = true ↔ ∃ t, IsValidPlan p t ∧ Within (logWeight p α β) B t) ∧
        (d.properTest vs B = true ↔ ∃ t, IsValidPlan p t ∧ ∀ l r,
          ProperSubtree (.join l r) t → logWeight p α β (JoinTree.join l r).leafSet ≤ B) := by
  obtain ⟨d,hp,rfl,rfl⟩ := Radius.Tree.exists_models p ht hr α β
  exact ⟨d,hp,rfl,rfl,fun _ hn he _ =>
    ⟨hp.threshold_iff hn he,hp.proper_threshold_iff hn he⟩⟩

/-- The two topologies use the same vertex table and signed increments. -/
theorem short_arms (I : X3C m r) :
    let t := I.gadget false
    let s := I.gadget true
    Fintype.card (X3C.Vertex m) = 13*m + 3 ∧
    (∀ x, |I.base x| ≤ 11*(m:ℤ)+7 ∧ |I.inc x - I.base x| ≤ 11*(m:ℤ)+7) ∧
    (queryGraph t.problem).IsTree ∧ (queryGraph t.problem).radius ≤ 3 ∧ Gap I t ∧
    (queryGraph s.problem).IsTree ∧ (queryGraph s.problem).radius ≤ 13 ∧
    (∀ x, x ≠ X3C.hub → (queryGraph s.problem).degree x ≤ 2) ∧ Gap I s := by
  exact ⟨X3C.size,I.weight_bound,(I.gadget false).isTree,I.gadget_radius_le_three,
    I.reduction false,(I.gadget true).isTree,I.path_radius_le_thirteen,
    I.path_nonhub_degree_le_two,I.reduction true⟩

/-- Repetition one gives the unbuffered instance. Larger repetitions keep the same
weight bound and are used by the bounded-center transfer. -/
theorem bounded_spider (I : X3C m r) {R : ℕ} (hR : 0 < R) :
    let d := Unary.tree I R
    Fintype.card (Unary.Vertex I R) ≤ 94*m^2*R ∧ (queryGraph d.problem).IsTree ∧
    (∀ x, x ≠ none → (queryGraph d.problem).degree x ≤ 2) ∧
    (∀ x, |d.base x| ≤ 3) ∧ (∀ e ∈ queryEdges d.problem, |d.edgeLog e| ≤ 3) ∧ Gap I d := by
  intro d
  refine ⟨(Unary.size_bounds I hR).2,d.isTree,Unary.tree_nonhub_degree_le_two I R,
    ?_,?_,Unary.reduction I hR⟩
  · intro x
    have h := Unary.tree_bounded I hR x
    change |(Unary.tree I R).base x| ≤ 3
    rw [abs_le]; omega
  · intro e he
    obtain ⟨x,hx,rfl⟩ := (d.mem_queryEdges_iff e).mp he
    rw [d.edgeLog_eq _ hx,abs_le]
    exact ⟨(Unary.tree_bounded I hR x).2.2.1,
      (Unary.tree_bounded I hR x).2.2.2.trans (by decide)⟩

/-- Instantiates the arbitrary-graph transfer on either X3C reduction. -/
theorem scaled {I : X3C m r} {d : TreeData V} (gap : Gap I d)
    (z : Coeff V ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ v, |z.vertex v| ≤ B) (he : ∀ e ∈ queryEdges d.problem, |z.edge e| ≤ B)
    {L : ℕ} (hl : 2 * FixedSmoothed.driftBound (Fintype.card V) B + Fintype.card V < L) :
    let value := cost (price d.problem d.coeff z L)
    let cap := (2:ℝ) ^ (FixedSmoothed.driftBound (Fintype.card V) B + Fintype.card V)
    ((∃ A, I.Cover A) → ∃ t, IsValidPlan d.problem t ∧ value t < cap) ∧
    ((¬∃ A, I.Cover A) → ∀ t, IsValidPlan d.problem t → cap < value t) := by
  intro value cap
  have cert (t) (ht : IsValidPlan d.problem t) :
      (Within d.weight 0 t → value t < cap) ∧ (¬Within d.weight 0 t → cap < value t) := by
    have h := FixedSmoothed.real_margin d.coeff z hb hv he hl ht 0
    simpa only [Int.cast_zero,mul_zero,zero_add,funext d.total_eq] using h
  constructor
  · intro h
    obtain ⟨t,ht,hw⟩ := gap.decision.mp h
    exact ⟨t,ht,(cert t ht).1 hw⟩
  · intro h t ht
    exact (cert t ht).2 (fun hw => h (gap.decision.mpr ⟨t,ht,hw⟩))

end JoinOrder.BottleneckSmoothed

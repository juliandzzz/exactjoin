import JoinOrderNext.H3Canonical
import JoinOrderNext.H3Extract
import JoinOrderNext.H3Gap
import JoinOrderNext.H3Lower
import JoinOrderNext.H3Prices
import JoinOrderNext.H3Ranked
import JoinOrderNext.H3Realize
import JoinOrderNext.H3Topology

/-! # Bridge between arbitrary binary plans and the discrete price model -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The hub meets terminal `a` strictly before it meets terminal `b` whenever
`a < b`. This condition is on subtrees of the supplied plan itself. -/
def FixedOrder (T : JoinTree (V n)) : Prop :=
  ∀ a b : Arm, a < b → ∃ t, Subtree t T ∧ V.hub ∈ t.leafSet ∧ V.term a ∈ t.leafSet ∧
    V.term b ∉ t.leafSet

variable [NeZero n]

private theorem ordered_plan {s : Sites n} {T : JoinTree (V n)}
    (hl : Layout s) (ho : Ordered s) (ht : Attached s T) : FixedOrder T := by
  intro a b hab
  obtain ⟨t, hsub, hset⟩ := ht (.del a)
  refine ⟨t, hsub, ?_⟩
  rw [hset]
  have hh : V.hub ∈ s (.del a) := (hl.self _).1
  exact ⟨hh, (hl.self _).2, fun hb => (ho a b hab).2 (hl.down _ _ ⟨hh, hb⟩)⟩

namespace Input
variable (p : Input n)

/-- Every plan below `4M` has exactly three seed cherries, and its cost dominates
the canonical price for the set of private completions in its own layout. -/
theorem decode (T : JoinTree (V n)) (ht : IsValidPlan p.problem T)
    (hu : COut p.problem T < 4 * p.M) :
    (QueryGraph.cherries T).length = 3 ∧ ∃ z, p.direct z ≤ COut p.problem T := by
  obtain ⟨s, hl, hc, hr⟩ := p.extract (edge_count n) T ht
  have h := p.bounds
  have hp := p.products h
  have pr := p.prices h hp
  rw [hr.cost] at hu ⊢
  have g := run_of_cheap pr hl hc hu
  exact ⟨hr.count.trans (cherry_count s hl g.shape),
    Taken s, lower h hp pr (p.ranked h hp) g⟩

/-- Conversely no masks are spurious, even with fixed delivery order. -/
theorem encode (z : Mask n) : ∃ T, IsValidPlan p.problem T ∧ FixedOrder T ∧
    (QueryGraph.cherries T).length = 3 ∧ COut p.problem T = p.direct z := by
  obtain ⟨s, hl, ho, hp⟩ := p.canonical (p.prices p.bounds (p.products p.bounds)) z
  obtain ⟨T, hr⟩ := p.realize (edge_count n) edges_ne s hl
  have hcost := hr.cost.trans hp
  have hu := hcost.trans_lt (p.direct_range z).2
  exact ⟨T, hr.valid, ordered_plan hl ho hr.sites, (p.decode T hr.valid hu).1, hcost⟩

/-- The direct prices characterize the unrestricted optimum, not just its
comparison with one cap. -/
theorem dominates (T : JoinTree (V n)) (ht : IsValidPlan p.problem T) :
    ∃ z, p.direct z ≤ COut p.problem T := by
  by_cases hu : COut p.problem T < 4 * p.M
  · exact (p.decode T ht hu).2
  · exact ⟨fun _ => false, (p.direct_range _).2.le.trans (le_of_not_gt hu)⟩

theorem optimal_iff (z : Mask n) :
    (∀ y, p.direct z ≤ p.direct y) ↔
    ∃ T, IsOptimalPlan p.problem T ∧ FixedOrder T ∧ (QueryGraph.cherries T).length = 3 ∧
      COut p.problem T = p.direct z := by
  constructor
  · intro hm
    obtain ⟨T, ht, ho, hc, hp⟩ := p.encode z
    refine ⟨T, ⟨ht, ?_⟩, ho, hc, hp⟩
    intro T' ht'
    obtain ⟨y, hy⟩ := p.dominates T' ht'
    exact hp.trans_le ((hm y).trans hy)
  · rintro ⟨T, ht, _, _, hp⟩ y
    obtain ⟨T', ht', _, _, hp'⟩ := p.encode y
    exact hp.symm.trans_le ((ht.2 T' ht').trans_eq hp')

end Input

end
end JoinOrder.H3

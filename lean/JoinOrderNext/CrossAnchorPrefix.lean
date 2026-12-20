import JoinOrderNext.PrefixReplay
import JoinOrderNext.PrefixInstances
import JoinOrderNext.PrefixCounterexample
import JoinOrderNext.PrefixChart

/-!
# Global cross-anchor prefixes

Ranked substitution need not strictly improve the primary cost. We first
normalize *any* plan by well-founded descent on its integer secondary cost,
then apply this to an unrestricted optimum. Neither argument charges a leaf.
-/

namespace JoinOrder.CrossAnchorPrefix

open JoinTree QueryGraph Finset

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  {p : Problem V} {rk : V → ℕ} {t : JoinTree V}

/-- Repeated replay terminates, without any discreteness assumption on primary costs. -/
theorem normalize (iso : Isotone p) (sub : OrderedSubstitution p rk) (ht : IsValidPlan p t) :
    ∃ u, IsValidPlan p u ∧ PrefixClosed p rk u ∧ COut p u ≤ COut p t := by
  induction t using (measure (tieCost p rk)).wf.induction with
  | h t ih =>
    by_cases h : PrefixClosed p rk t
    · exact ⟨t, ht, h, le_rfl⟩
    obtain ⟨v, hv, hc, hd, _⟩ := split_and_replay iso sub ht h
    obtain ⟨u, hu, hp, hcost⟩ := ih v hd hv
    exact ⟨u, hu, hp, hcost.trans hc⟩

/-- The concrete-cut chart returns one unrestricted optimum. It may break primary-cost
ties arbitrarily; normalizing its answer gives the prefix-closed witness. -/
theorem chart_exact (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (hr : Ranked p rk) (iso : Isotone p) (sub : OrderedSubstitution p rk) :
    ∃ t, chart p rk (Fintype.card V) univ = {t} ∧ IsOptimalPlan p t := by
  have dominates (s) (hs : IsValidPlan p s) :
      ∃ u ∈ chart p rk (Fintype.card V) univ, COut p u ≤ COut p s := by
    obtain ⟨v, hv, hp, hle⟩ := normalize iso sub hs
    obtain ⟨u, hu, hcost⟩ := chart_complete hc hn hr ⟨rfl, hv.1.1, hv.2⟩ hp (card_le_univ _)
    rw [hv.1.2] at hu
    exact ⟨u, hu, hcost.trans hle⟩
  obtain ⟨s, hs⟩ := XPComplete.exists_valid hc
  obtain ⟨t, ht, _⟩ := dominates s hs
  have he := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht)
    (by rw [card_singleton]; exact chart_card ..)).symm
  refine ⟨t, he, on_univ_iff_valid.mp (chart_sound ht), fun v hv => ?_⟩
  obtain ⟨u, hu, hcost⟩ := dominates v hv
  rw [he, mem_singleton] at hu
  exact hu ▸ hcost

/-- Theorem 1. The same strict ranking works at every internal support.
No sign assumption on the charges is needed until the strict-budget bound. -/
theorem exists_prefix_optimal (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (hr : Ranked p rk) (iso : Isotone p) (sub : OrderedSubstitution p rk) :
    ∃ t, IsValidPlan p t ∧ IsOptimalPlan p t ∧ PrefixClosed p rk t := by
  obtain ⟨t, _, ht⟩ := chart_exact hc hn hr iso sub
  obtain ⟨u, hu, hp, hle⟩ := normalize iso sub ht.1
  exact ⟨u, hu, ⟨hu, fun v hv => hle.trans (ht.2 v hv)⟩, hp⟩

section Budget

open XPComplete

noncomputable def cappedChart (p : Problem V) [DecidableRel p.Adj] (rk : V → ℕ) (U : ℚ) :
    Finset (JoinTree V) :=
  if (core p).card ≤ 2 * hD p U + 2 * cyclomatic p then
    (chart p rk (Fintype.card V) univ).filter (fun t => COut p t < U)
  else ∅

/-- Corollary 2, in terms of actual candidate transitions. With the size gate open,
the strict decision returns the unrestricted optimum exactly when it is below `U`.
Closing the gate rules out any strict improver before building the chart. -/
theorem cappedChart_exact [DecidableRel p.Adj] (hc : (queryGraph p).Connected)
    (hn : 3 ≤ Fintype.card V) (hr : Ranked p rk) (iso : Isotone p)
    (sub : OrderedSubstitution p rk) (h0 : ∀ S, 0 ≤ p.card S) (U : ℚ) :
    ((cappedChart p rk U).Nonempty ↔ ∃ t, IsValidPlan p t ∧ COut p t < U) ∧
    (∀ t ∈ cappedChart p rk U, IsOptimalPlan p t ∧ COut p t < U) ∧
    (if (core p).card ≤ 2 * hD p U + 2 * cyclomatic p then
      ∑ S : Finset V, (cuts p rk S).card else 0) ≤
      3 ^ (2 * hD p U + 2 * cyclomatic p) * (2 * Fintype.card V + 1) ^ 2 := by
  unfold cappedChart
  split
  · rename_i hsize
    obtain ⟨t, he, ht⟩ := chart_exact hc hn hr iso sub
    rw [he, total_cuts]
    refine ⟨⟨?_, ?_⟩, ?_, (splitChart_card p rk).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsize))⟩
    · rintro ⟨v, hv⟩
      obtain ⟨hm, hu⟩ := mem_filter.mp hv
      rw [mem_singleton] at hm
      exact ⟨t, ht.1, hm ▸ hu⟩
    · rintro ⟨v, hv, hu⟩
      exact ⟨t, mem_filter.mpr ⟨mem_singleton_self _, (ht.2 v hv).trans_lt hu⟩⟩
    · intro v hv
      obtain ⟨hm, hu⟩ := mem_filter.mp hv
      rw [mem_singleton] at hm
      exact ⟨hm.symm ▸ ht, hu⟩
  · rename_i hsize
    refine ⟨⟨fun h => (Finset.not_nonempty_empty h).elim, ?_⟩,
      fun _ h => (notMem_empty _ h).elim, Nat.zero_le _⟩
    rintro ⟨v, hv, hu⟩
    exact (hsize (core_bound hc hn iso h0 hv hu)).elim

end Budget

/-- A rank on the original pendants is shared by *every* internal support. -/
def HasRankedOptimum (p : Problem V) : Prop :=
  ∃ (rk : V → ℕ) (t : JoinTree V),
    Ranked p rk ∧ IsValidPlan p t ∧ IsOptimalPlan p t ∧ PrefixClosed p rk t

theorem ranked_optimal (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (h : ∃ rk : V → ℕ, Ranked p rk ∧ Isotone p ∧ OrderedSubstitution p rk) :
    HasRankedOptimum p := by
  obtain ⟨rk, hr, iso, sub⟩ := h
  obtain ⟨t, ht⟩ := exists_prefix_optimal hc hn hr iso sub
  exact ⟨rk, t, hr, ht⟩

/-- In particular, tree-constrained Huffman with positive vertex weights. -/
theorem additive_optimal (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (hcard : ∀ S, ConnectedSupport p S → p.card S = ∑ v ∈ S, w v) :
    HasRankedOptimum p :=
  ranked_optimal hc hn (exists_rank_additive w hw hcard)

/-- Uniformly expanding factorized graphs, with an arbitrary common nonnegative floor. -/
theorem clipped_optimal (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    (d : XPBounds.Factors p)
    (h : ∀ x, 1 ≤ d.base x * ∏ e ∈ (queryEdges p).filter (x ∈ ·), min 1 (d.sel e)) :
    HasRankedOptimum p :=
  ranked_optimal hc hn (exists_rank_clipped d h)

/-- On a tree it suffices to check each oriented edge multiplier individually. -/
theorem tree_optimal (ht : (queryGraph p).IsTree) (hn : 3 ≤ Fintype.card V)
    (d : XPBounds.Factors p)
    (hq : ∀ x y, (queryGraph p).Adj x y → 1 ≤ d.base x * d.sel {x, y}) :
    HasRankedOptimum p :=
  ranked_optimal ht.connected hn (exists_rank_tree d ht.isAcyclic hq)

end JoinOrder.CrossAnchorPrefix

import JoinOrderNext.TreeClsMTRank
import Mathlib.Data.Finset.Max

/-!
# Orientation of valid plans on rooted trees

For an oriented subtree, the internal edges are indexed by all leaves except
the apex. Conversely, a crossing edge between disjoint oriented subtrees must
leave one of their apices. This lets us orient any valid plan using only child
swaps, without changing its supports or root-inclusive cost.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V]

/-- `q` includes the entering edge. Its root coordinate is never charged by an oriented plan. -/
def Rooted.data (_G : Rooted V) (mul : Bool) (b e : V → ℚ) : Data V where
  mul := mul
  b := b
  q i := if mul then b i * e i else b i + e i

variable {G : Rooted V} {t : JoinTree V}

private theorem apex_root (h : Oriented G t) (hr : G.root ∈ t.leafSet) :
    apex t = G.root := G.anti (h.cone hr) (G.all _)

private theorem internal_edges (h : Oriented G t) :
    (t.leafSet.filter fun i => i ≠ G.root ∧ G.par i ∈ t.leafSet) = t.leafSet.erase (apex t) := by
  ext i
  rw [mem_filter, mem_erase]
  constructor
  · rintro ⟨hi, hn, hp⟩
    refine ⟨?_, hi⟩
    rintro rfl
    exact G.parent _ hn (h.cone hp)
  · rintro ⟨hne, hi⟩
    refine ⟨hi, ?_, h.closed hi hne⟩
    rintro rfl
    exact hne (apex_root h hi).symm

private theorem parent_at_cut (h : Oriented G t) {S : Finset V} (hd : Disjoint t.leafSet S)
    {i : V} (hi : i ∈ t.leafSet) (hp : G.par i ∈ S) : G.par (apex t) ∈ S := by
  by_cases he : i = apex t
  · rwa [← he]
  · exact (disjoint_left.mp hd (h.closed hi he) hp).elim

variable [Fintype V]

/-- Charge all vertices and all internal edges, indexing edges by the child. -/
def Rooted.problem (G : Rooted V) (mul : Bool) (b e : V → ℚ) : Problem V where
  Adj i j := i ≠ G.root ∧ G.par i = j
  card X :=
    let edges := X.filter fun i => i ≠ G.root ∧ G.par i ∈ X
    if mul then (∏ i ∈ X, b i) * ∏ i ∈ edges, e i
    else (∑ i ∈ X, b i) + ∑ i ∈ edges, e i

variable {mul : Bool} {b e : V → ℚ}

private theorem oriented_on (h : Oriented G t) : On (G.problem mul b e) t.leafSet t := by
  induction h with
  | leaf => simp [On, NoCrossProducts]
  | @join l r _ _ hd hp il ir =>
    have hn : apex r ≠ G.root := by
      intro he
      rw [he, G.par_root, ← he] at hp
      exact disjoint_left.mp hd hp (apex_mem r)
    exact ⟨rfl, List.nodup_append'.mpr
      ⟨il.2.1, ir.2.1, List.disjoint_toFinset_iff_disjoint.mp hd⟩,
      ⟨_, hp, _, apex_mem r, .inr ⟨hn, rfl⟩⟩, il.2.2, ir.2.2⟩

/-- Orientation certifies both duplicate freedom and a crossing edge at every join. -/
theorem to_valid (h : Oriented G t) (hall : t.leafSet = univ) :
    IsValidPlan (G.problem mul b e) t := by
  apply on_univ_iff_valid.mp
  rw [← hall]
  exact oriented_on h

private theorem oriented_mass (h : Oriented G t) :
    (G.data mul b e).mass t = (G.problem mul b e).card t.leafSet := by
  cases mul <;> simp only [Rooted.problem, Rooted.data, Data.mass, Data.op, Data.agg,
    internal_edges h, Bool.false_eq_true, ite_false, ite_true]
  · rw [sum_add_distrib, ← add_assoc, add_sum_erase _ b (apex_mem t)]
  · rw [prod_mul_distrib, ← mul_assoc, mul_prod_erase _ b (apex_mem t)]

/-- Cost agrees on every oriented subtree, even when it does not contain the root. -/
theorem oriented_cost (h : Oriented G t) :
    (G.data mul b e).cost t = COut (G.problem mul b e) t := by
  induction h with
  | leaf => rfl
  | join hl hr hd hp il ir =>
    rw [Data.cost, COut, oriented_mass (.join hl hr hd hp), il, ir]

/-- Change only the orientation of binary nodes. Neither preparations nor the
sets charged by individual joins can change. -/
inductive Reorient : JoinTree V → JoinTree V → Prop where
  | leaf (v : V) : Reorient (.leaf v) (.leaf v)
  | straight {l r u v : JoinTree V} (hl : Reorient l u) (hr : Reorient r v) :
      Reorient (.join l r) (.join u v)
  | reverse {l r u v : JoinTree V} (hl : Reorient l u) (hr : Reorient r v) :
      Reorient (.join l r) (.join v u)

private theorem orient_on {S : Finset V} (h : On (G.problem mul b e) S t) :
    ∃ u, Reorient t u ∧ Oriented G u ∧ u.leafSet = S ∧
      COut (G.problem mul b e) u = COut (G.problem mul b e) t := by
  induction t generalizing S with
  | leaf i => exact ⟨.leaf i, .leaf i, .leaf i, h.1, rfl⟩
  | join l r il ir =>
    obtain ⟨hl, hr, hS, hd, hc, _⟩ := joinChildren h
    obtain ⟨u, hlu, hu, eu, cu⟩ := il hl
    obtain ⟨v, hrv, hv, ev, cv⟩ := ir hr
    rw [← eu, ← ev] at hd hc
    obtain ⟨i, hi, j, hj, hij | hji⟩ := hc
    · have hp : G.par i ∈ v.leafSet := hij.2.symm ▸ hj
      refine ⟨.join v u, .reverse hlu hrv, .join hv hu hd.symm (parent_at_cut hu hd hi hp), ?_, ?_⟩
      · rw [leafSet_join, ev, eu, union_comm, hS]
      · rw [COut_join, COut_join, ev, eu, union_comm, cv, cu, add_right_comm]
    · have hp : G.par j ∈ u.leafSet := hji.2.symm ▸ hi
      refine ⟨.join u v, .straight hlu hrv, .join hu hv hd (parent_at_cut hv hd.symm hj hp), ?_, ?_⟩
      · rw [leafSet_join, eu, ev, hS]
      · rw [COut_join, COut_join, eu, ev, cu, cv]

/-- Every valid plan has an oriented representative of exactly the same cost. -/
theorem orient_valid (h : IsValidPlan (G.problem mul b e) t) :
    ∃ u, Reorient t u ∧ Oriented G u ∧ apex u = G.root ∧ u.leafSet = univ ∧
      (G.data mul b e).cost u = COut (G.problem mul b e) t := by
  obtain ⟨u, hs, hu, hall, hc⟩ := orient_on (on_univ_iff_valid.mpr h)
  exact ⟨u, hs, hu, apex_root hu (hall.symm ▸ mem_univ _), hall, (oriented_cost hu).trans hc⟩

/-- An outside vertex with largest cone must have its parent inside: every
nonroot cone is strictly contained in the cone of its parent. -/
private theorem next_vertex {S : Finset V} (hr : G.root ∈ S) (hS : S ≠ univ) :
    ∃ i ∉ S, G.par i ∈ S := by
  have hne : (univ \ S).Nonempty := sdiff_nonempty.mpr (mt univ_subset_iff.mp hS)
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun j => (G.cone j).card) hne
  have hout := (mem_sdiff.mp hi).2
  have hp := G.parent i (ne_of_mem_of_not_mem hr hout).symm
  have hneq : i ≠ G.par i := ne_of_mem_of_not_mem (G.self i) hp
  have hsub : G.cone i ⊂ G.cone (G.par i) :=
    ⟨G.below ((G.cut _ _ hneq).mp (G.self _)), fun h => hp (h (G.self _))⟩
  refine ⟨i, hout, ?_⟩
  by_contra hn
  exact (card_lt_card hsub).not_ge (hmax _ (mem_sdiff.mpr ⟨mem_univ _, hn⟩))

/-- Starting at the root, grow a plan by attaching one new vertex at a time. -/
theorem exists_oriented (G : Rooted V) :
    ∃ t, Oriented G t ∧ apex t = G.root ∧ t.leafSet = univ := by
  let P (S : Finset V) := ∃ t, Oriented G t ∧ apex t = G.root ∧ t.leafSet = S
  suffices grow : ∀ S, P S → P univ from grow {G.root} ⟨.leaf G.root, .leaf _, rfl, rfl⟩
  intro S
  refine strongDownwardInductionOn (p := fun S => P S → P univ) S ?_ (card_le_univ _)
  rintro T ih _ ⟨t, ht, ha, rfl⟩
  by_cases hall : t.leafSet = univ
  · exact ⟨t, ht, ha, hall⟩
  have hr : G.root ∈ t.leafSet := ha ▸ apex_mem t
  obtain ⟨i, hi, hp⟩ := next_vertex hr hall
  refine ih (card_le_univ _) (ssubset_insert hi)
    ⟨.join t (.leaf i), .join ht (.leaf i) (disjoint_singleton_right.mpr hi) hp, ha, ?_⟩
  rw [leafSet_join, leafSet_leaf, union_singleton]

end JoinOrder.TreeClsMT

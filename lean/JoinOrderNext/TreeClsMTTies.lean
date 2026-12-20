import JoinOrderNext.TreeClsMTRank
import Mathlib.Topology.Instances.Rat

/-!
# Consistent pendant ties

Perturb the entering charges, leaving the model and singleton bases unchanged. For
a fixed support and apex, the finite family of oriented plans has a common right
neighborhood of zero on which every strict cost comparison persists.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree Filter Topology

variable {V : Type*} [DecidableEq V]

theorem bounded_oriented_finite [Fintype V] (G : Rooted V) (n : ℕ) :
    {u : JoinTree V | Oriented G u ∧ u.leafSet.card ≤ n}.Finite := by
  have hpos (u : JoinTree V) : 0 < u.leafSet.card := card_pos.mpr ⟨_, apex_mem u⟩
  induction n with
  | zero =>
    exact Set.finite_empty.subset fun u hu => ((hpos u).not_ge hu.2).elim
  | succ n ih =>
    refine ((Set.finite_range JoinTree.leaf).union (Set.Finite.image2 JoinTree.join ih ih)).subset ?_
    rintro u ⟨hu, hcard⟩
    cases hu with
    | leaf v => exact .inl ⟨v, rfl⟩
    | @join l r hl hr hd _ =>
      rw [leafSet_join, card_union_of_disjoint hd] at hcard
      have hleft := hpos l
      have hright := hpos r
      exact .inr ⟨l, ⟨hl, by omega⟩, r, ⟨hr, by omega⟩, rfl⟩

private def perturb (d : Data V) (ord : V → ℕ) (δ : ℚ) : Data V :=
  { d with q := fun i => d.q i + δ * ord i }

private theorem continuous_perturbed_cost (d : Data V) (ord : V → ℕ) (u : JoinTree V) :
    Continuous fun δ => (perturb d ord δ).cost u := by
  induction u with
  | leaf => exact continuous_const
  | join l r hl hr =>
    have hq (i : V) : Continuous fun δ : ℚ => d.q i + δ * ord i :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hm : Continuous fun δ => (perturb d ord δ).mass (.join l r) := by
      cases h : d.mul <;> simp [Data.mass, Data.op, Data.agg, perturb, h]
      · exact continuous_const.add (continuous_finsetSum _ fun i _ => hq i)
      · exact continuous_const.mul (continuous_finsetProd _ fun i _ => hq i)
    exact (hm.add hl).add hr

private theorem exists_gap_preserving_step (d : Data V) (ord : V → ℕ)
    {plans : Set (JoinTree V)} (hf : plans.Finite) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ u ∈ plans, ∀ v ∈ plans, d.cost u < d.cost v →
      (perturb d ord δ).cost u < (perturb d ord δ).cost v := by
  have hzero : perturb d ord 0 = d := by simp [perturb]
  have h : ∀ᶠ δ in 𝓝 (0 : ℚ), ∀ u ∈ plans, ∀ v ∈ plans, d.cost u < d.cost v →
      (perturb d ord δ).cost u < (perturb d ord δ).cost v := by
    refine hf.eventually_all.mpr fun u _ => hf.eventually_all.mpr fun v _ => ?_
    apply eventually_imp_distrib_left.mpr
    intro huv
    exact (continuous_perturbed_cost d ord u).continuousAt.eventually_lt
      (continuous_perturbed_cost d ord v).continuousAt (by simpa only [hzero] using huv)
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℚ), 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists

/-- Some perturbation separates the prescribed pendant order and shares an optimum
with the original data, on the given support with the given apex. -/
theorem exists_separated_best [Fintype V] {G : Rooted V} {d : Data V} {ord : V → ℕ}
    {t : JoinTree V} (hd : d.Positive) (ho : Respects G d ord) (ht : Oriented G t) :
    ∃ (d' : Data V) (u : JoinTree V), d'.Positive ∧ Separates G d' ord ∧
      Best G d' u ∧ Best G d u ∧ u.leafSet = t.leafSet ∧ apex u = apex t := by
  let plans := {v : JoinTree V | Oriented G v ∧ v.leafSet = t.leafSet ∧ apex v = apex t}
  have hf : plans.Finite := by
    apply (bounded_oriented_finite G t.leafSet.card).subset
    exact fun _ hv => ⟨hv.1, le_of_eq (congrArg Finset.card hv.2.1)⟩
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_preserving_step d ord hf
  let d' := perturb d ord δ
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image plans d'.cost hf ⟨t, ht, rfl, rfl⟩
  have hmem (v : JoinTree V) (hv : Oriented G v) (ha : apex v = apex u)
      (hs : v.leafSet = u.leafSet) : v ∈ plans :=
    ⟨hv, hs.trans hu.2.1, ha.trans hu.2.2⟩
  refine ⟨d', u, ?_, ?_, ⟨hu.1, ?_⟩, ⟨hu.1, ?_⟩, hu.2⟩
  · intro hm
    exact ⟨(hd hm).1, fun i => add_pos_of_pos_of_nonneg ((hd hm).2 i)
      (mul_nonneg hδ.le (Nat.cast_nonneg (ord i)))⟩
  · intro i hi j hj hij
    exact add_lt_add_of_le_of_lt (ho i hi j hj hij)
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hδ)
  · exact fun v hv ha hs => hmin v (hmem v hv ha hs)
  · intro v hv ha hs
    have hv' := hmem v hv ha hs
    exact le_of_not_gt fun hlt => (hmin v hv').not_gt (hgap v hv' u hu hlt)

end JoinOrder.TreeClsMT

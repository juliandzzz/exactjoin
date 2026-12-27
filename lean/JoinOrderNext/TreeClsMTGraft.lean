import JoinOrderNext.TreeClsMTRank

/-!
# Contracting and expanding a single port

For C the prepared tree has apex `i`; for P the receiving tree has apex `i`.
In either case only the receiving tree sees packed data. Its port contributes
the mass of the preparation at the apex, and its entering weight elsewhere.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V]
variable {G : Rooted V} {d : Data V} {i : V} {x z l r t : JoinTree V}

theorem graft_eq_of_notMem (x : JoinTree V) (h : i ∉ z.leafSet) : graft i x z = z := by
  induction z with
  | leaf v =>
    have hv : v ≠ i := ne_of_mem_of_not_mem (apex_mem (.leaf v)) h
    simp [hv]
  | join l r il ir =>
    simp only [leafSet_join, mem_union, not_or] at h
    rw [graft, il h.1, ir h.2]

theorem leafSet_graft (hiz : i ∈ z.leafSet) (hix : i ∈ x.leafSet) :
    (graft i x z).leafSet = x.leafSet ∪ z.leafSet := by
  induction z with
  | leaf v =>
    have : i = v := mem_singleton.mp hiz
    subst v
    simp [hix]
  | join l r il ir =>
    rw [leafSet_join] at hiz
    rw [graft, leafSet_join, leafSet_join]
    by_cases hl : i ∈ l.leafSet
    · rw [il hl]
      by_cases hr : i ∈ r.leafSet
      · rw [ir hr, union_assoc, union_left_comm l.leafSet, ← union_assoc, union_idempotent]
      · rw [graft_eq_of_notMem x hr, union_assoc]
    · rw [graft_eq_of_notMem x hl, ir ((mem_union.mp hiz).resolve_left hl), union_left_comm]

private theorem apex_graft (i : V) (x z : JoinTree V) :
    apex (graft i x z) = if apex z = i then apex x else apex z := by
  induction z with
  | leaf v => by_cases hv : v = i <;> simp [hv]
  | join l r il _ => exact il

theorem apex_graft_c (z : JoinTree V) (h : apex x = i) : apex (graft i x z) = apex z := by
  rw [apex_graft, h]
  split <;> simp_all

theorem apex_graft_p (x : JoinTree V) (h : apex z = i) : apex (graft i x z) = apex x := by
  rw [apex_graft, ite_eq_left h]

theorem Oriented.graft (hx : Oriented G x) (hz : Oriented G z)
    (hiz : i ∈ z.leafSet) (hix : i ∈ x.leafSet) (hd : Disjoint (z.leafSet.erase i) x.leafSet)
    (ha : apex x = i ∨ apex z = i) : Oriented G (graft i x z) := by
  induction hz with
  | leaf v =>
    have : i = v := mem_singleton.mp hiz
    subst v
    simpa using hx
  | @join l r hl hr hlr hp il ir =>
    rw [leafSet_join] at hiz
    rw [leafSet_join, erase_union_distrib, disjoint_union_left] at hd
    rw [TreeClsMT.graft]
    rcases mem_union.mp hiz with hil | hir
    · have hnr := disjoint_left.mp hlr hil
      rw [graft_eq_of_notMem x hnr]
      refine .join (il hil hd.1 ha) hr ?_ ?_
      · rw [leafSet_graft hil hix, disjoint_union_left]
        exact ⟨(erase_eq_of_notMem hnr ▸ hd.2).symm, hlr⟩
      · rw [leafSet_graft hil hix]
        exact mem_union_right _ hp
    · have hnl := disjoint_left.mp hlr.symm hir
      have hc := ha.resolve_right (ne_of_mem_of_not_mem (apex_mem l) hnl)
      rw [graft_eq_of_notMem x hnl]
      refine .join hl (ir hir hd.2 (.inl hc)) ?_ ?_
      · rw [leafSet_graft hir hix, disjoint_union_right]
        exact ⟨erase_eq_of_notMem hnl ▸ hd.1, hlr⟩
      · rwa [apex_graft_c r hc]

namespace Data

variable (d : Data V) {S T : Finset V}

private theorem agg_pack_away (x : JoinTree V) (hi : i ∉ S) :
    (d.pack i x).agg (d.pack i x).q S = d.agg d.q S := by
  have he : ∀ v ∈ S, (d.pack i x).q v = d.q v := fun _ hv =>
    Function.update_of_ne (ne_of_mem_of_not_mem hv hi) _ _
  unfold agg
  change (if d.mul then _ else _) = _
  rw [prod_congr rfl he, sum_congr rfl he]

private theorem agg_disjoint (hd : Disjoint S T) :
    d.agg d.q (S ∪ T) = d.op (d.agg d.q S) (d.agg d.q T) := by
  unfold agg op
  split <;> simp only [prod_union hd, sum_union hd]

private theorem agg_pack_port (hi : i ∈ S) (hd : Disjoint (S.erase i) x.leafSet) :
    (d.pack i x).agg (d.pack i x).q S = d.agg d.q (x.leafSet ∪ S.erase i) := by
  have h : ∀ e : Data V, e.agg e.q S = e.op (e.q i) (e.agg e.q (S.erase i)) := by
    intro e
    unfold agg op
    split
    · exact (mul_prod_erase _ _ hi).symm
    · exact (add_sum_erase _ _ hi).symm
  rw [h (d.pack i x), d.agg_pack_away x (notMem_erase i S), d.agg_disjoint hd.symm]
  simp only [pack, op, weight, Function.update_self]

/-- Each support above the port has the same charge before and after expansion. -/
theorem mass_graft (hiz : i ∈ z.leafSet) (hix : i ∈ x.leafSet)
    (hd : Disjoint (z.leafSet.erase i) x.leafSet) :
    d.mass (graft i x z) = (d.pack i x).mass z := by
  unfold mass
  rw [leafSet_graft hiz hix, ← union_erase_of_mem hix z.leafSet, erase_union_distrib, apex_graft]
  by_cases ha : apex z = i
  · have hn := disjoint_left.mp hd.symm (apex_mem x)
    rw [ite_eq_left ha, ha, erase_eq_of_notMem hn, d.agg_pack_away x (notMem_erase i _),
      d.agg_disjoint (hd.symm.mono_left (erase_subset _ _))]
    simp only [pack, mass, op, Function.update_self]
    split <;> simp only [mul_assoc, add_assoc]
  · have hn := disjoint_left.mp hd (mem_erase.mpr ⟨ha, apex_mem z⟩)
    have hi := mem_erase.mpr ⟨Ne.symm ha, hiz⟩
    rw [ite_eq_right ha, erase_eq_of_notMem hn, erase_right_comm,
      d.agg_pack_port hi (hd.mono_left ?_)]
    · simp only [pack, op, Function.update_of_ne ha]
    · exact erase_subset_erase i (erase_subset _ _)

private theorem cost_pack_away (x : JoinTree V) (hi : i ∉ z.leafSet) :
    (d.pack i x).cost z = d.cost z := by
  induction z with
  | leaf => rfl
  | join l r il ir =>
    have hn := ne_of_mem_of_not_mem (apex_mem _) hi
    have hs := d.agg_pack_away x (notMem_mono (erase_subset (apex (join l r)) _) hi)
    simp only [leafSet_join, mem_union, not_or] at hi
    rw [cost, cost, il hi.1, ir hi.2, mass, mass, hs]
    simp only [pack, op, Function.update_of_ne hn]

/-- Packed leaves carry no preparation cost; expansion adds it exactly once. -/
theorem cost_graft (hz : Oriented G z) (hiz : i ∈ z.leafSet) (hix : i ∈ x.leafSet)
    (hd : Disjoint (z.leafSet.erase i) x.leafSet) :
    d.cost (graft i x z) = d.cost x + (d.pack i x).cost z := by
  induction hz with
  | leaf v =>
    have : i = v := mem_singleton.mp hiz
    subst v
    simp
  | @join l r hl hr hlr hp il ir =>
    have hm := d.mass_graft hiz hix hd
    rw [leafSet_join] at hiz
    rw [leafSet_join, erase_union_distrib, disjoint_union_left] at hd
    rw [graft] at hm ⊢
    rw [cost, cost, hm]
    rcases mem_union.mp hiz with hil | hir
    · have hnr := disjoint_left.mp hlr hil
      rw [graft_eq_of_notMem x hnr, d.cost_pack_away x hnr, il hil hd.1]
      ac_rfl
    · have hnl := disjoint_left.mp hlr.symm hir
      rw [graft_eq_of_notMem x hnl, d.cost_pack_away x hnl, ir hir hd.2]
      ac_rfl

end Data

theorem Best.left (hb : Best G d (.join l r)) : Best G d l := by
  obtain ⟨_ | ⟨hl, hr, hd, hp⟩, h⟩ := hb
  refine ⟨hl, ?_⟩
  intro u hu ha hs
  have hjoin := Oriented.join hu hr (hs.symm ▸ hd) (hs.symm ▸ hp)
  have hle := h _ hjoin ha (by rw [leafSet_join, leafSet_join, hs])
  have hm : d.mass (.join u r) = d.mass (.join l r) := by
    simp only [Data.mass, apex, leafSet_join, ha, hs]
  rwa [Data.cost, Data.cost, hm, add_le_add_iff_right, add_le_add_iff_left] at hle

theorem Best.right (hb : Best G d (.join l r)) : Best G d r := by
  obtain ⟨_ | ⟨hl, hr, hd, hp⟩, h⟩ := hb
  refine ⟨hr, ?_⟩
  intro u hu ha hs
  have hjoin := Oriented.join hl hu (hs.symm ▸ hd) (ha.symm ▸ hp)
  have hle := h _ hjoin rfl (by rw [leafSet_join, leafSet_join, hs])
  have hm : d.mass (.join l u) = d.mass (.join l r) := by
    simp only [Data.mass, apex, leafSet_join, hs]
  rwa [Data.cost, Data.cost, hm, add_le_add_iff_left] at hle

theorem Best.subtree (hb : Best G d t) (hs : Subtree x t) : Best G d x := by
  induction hs with
  | refl => exact hb
  | left _ ih => exact ih hb.left
  | right _ ih => exact ih hb.right

private theorem subtree_graft (x : JoinTree V) (hiz : i ∈ z.leafSet) :
    Subtree x (graft i x z) := by
  induction z with
  | leaf v =>
    have : i = v := mem_singleton.mp hiz
    subst v
    simpa using Subtree.refl x
  | join l r il ir =>
    rw [leafSet_join] at hiz
    rcases mem_union.mp hiz with hil | hir
    · exact .left (il hil)
    · exact .right (ir hir)

/-- Both children of an optimal C or P substitution are optimal for their own inputs. -/
theorem Best.split_graft (hb : Best G d (graft i x z)) (hx : Oriented G x) (hz : Oriented G z)
    (hiz : i ∈ z.leafSet) (hix : i ∈ x.leafSet) (hd : Disjoint (z.leafSet.erase i) x.leafSet)
    (ha : apex x = i ∨ apex z = i) : Best G d x ∧ Best G (d.pack i x) z := by
  refine ⟨hb.subtree (subtree_graft x hiz), hz, ?_⟩
  intro u hu hau hsu
  have hiu : i ∈ u.leafSet := hsu.symm ▸ hiz
  have hdu : Disjoint (u.leafSet.erase i) x.leafSet := hsu.symm ▸ hd
  have hgu := hx.graft hu hiu hix hdu (hau.symm ▸ ha)
  have hle := hb.2 _ hgu (by rw [apex_graft, apex_graft, hau])
    (by rw [leafSet_graft hiu hix, leafSet_graft hiz hix, hsu])
  rwa [d.cost_graft hz hiz hix hd, d.cost_graft hu hiu hix hdu, add_le_add_iff_left] at hle

private theorem subtree_support_graft (hs : Subtree x t) : x.leafSet ⊆ t.leafSet := by
  induction hs with
  | refl => exact Subset.rfl
  | left _ ih => rw [leafSet_join]; exact ih.trans subset_union_left
  | right _ ih => rw [leafSet_join]; exact ih.trans subset_union_right

/-- Collapse a complete descendant slice to its apex. Completeness of the slice
ensures that no surviving right child needs an attachment point removed by the collapse. -/
theorem exists_graft_c (hs : Subtree x t) (ht : Oriented G t) (hi : i = apex x)
    (hc : t.leafSet ∩ G.cone i = x.leafSet) :
    ∃ z, Oriented G z ∧ t = graft i x z ∧ z.leafSet = insert i (t.leafSet \ x.leafSet) ∧
      apex z = apex t := by
  have hix : i ∈ x.leafSet := hi.symm ▸ apex_mem x
  have hxc : x.leafSet ⊆ G.cone i := hc.symm.subset.trans inter_subset_right
  replace hc := hc.subset
  induction hs with
  | refl => exact ⟨.leaf i, .leaf i, by simp, by simp, hi⟩
  | @left l r hs ih =>
    obtain _ | ⟨hl, hr, hd, hp⟩ := ht
    rw [leafSet_join] at hc
    have hxl := subtree_support_graft hs
    obtain ⟨z, hz, he, hsz, haz⟩ := ih hl ((inter_subset_inter_right subset_union_left).trans hc)
    have hnr := disjoint_left.mp hd (hxl hix)
    have hpr : G.par (apex r) ∉ x.leafSet := by
      intro h
      have har := (G.cut i _ (ne_of_mem_of_not_mem (apex_mem r) hnr)).mp (hxc h)
      have hx := hc (mem_inter.mpr ⟨mem_union_right _ (apex_mem r), har⟩)
      exact disjoint_left.mp hd (hxl hx) (apex_mem r)
    have hzl : z.leafSet ⊆ l.leafSet := hsz.symm ▸ insert_subset_iff.mpr ⟨hxl hix, sdiff_subset⟩
    refine ⟨.join z r, .join hz hr (hd.mono_left hzl) ?_, ?_, ?_, haz⟩
    · rw [hsz]
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hp, hpr⟩)
    · rw [graft, graft_eq_of_notMem x hnr, he]
    · rw [leafSet_join, leafSet_join, hsz, union_sdiff_distrib,
        sdiff_eq_self_of_disjoint (hd.symm.mono_right hxl), insert_union]
  | @right l r hs ih =>
    obtain _ | ⟨hl, hr, hd, hp⟩ := ht
    rw [leafSet_join] at hc
    have hxr := subtree_support_graft hs
    obtain ⟨z, hz, he, hsz, haz⟩ := ih hr ((inter_subset_inter_right subset_union_right).trans hc)
    have hnl := disjoint_left.mp hd.symm (hxr hix)
    have hzr : z.leafSet ⊆ r.leafSet := hsz.symm ▸ insert_subset_iff.mpr ⟨hxr hix, sdiff_subset⟩
    refine ⟨.join l z, .join hl hz (hd.mono_right hzr) (haz.symm ▸ hp), ?_, ?_, rfl⟩
    · rw [graft, graft_eq_of_notMem x hnl, he]
    · rw [leafSet_join, leafSet_join, hsz, union_sdiff_distrib,
        sdiff_eq_self_of_disjoint (hd.mono_right hxr), union_insert]

end JoinOrder.TreeClsMT

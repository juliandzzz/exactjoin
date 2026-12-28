import JoinOrderNext.TreeClsMTState

/-!
# Inverting postponement on an inward spine

The first attachment at `i` certifies that the old seed is outside its cone.
Replacing the seed by the single port `par i` preserves every attachment:
only the entrance edge can have its parent outside the cone.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V}
  {a r : JoinTree V} {R : List (JoinTree V)} {i : V}

private theorem oriented_seed (h : Oriented G (appendSpine a R)) : Oriented G a := by
  induction R generalizing a with
  | nil => exact h
  | cons r R ih =>
    cases ih (a := .join a r) h with
    | join ha _ _ _ => exact ha

private theorem exterior (h : Oriented G (.join a r)) (hi : apex r = i) :
    Disjoint a.leafSet (G.cone i) ∧ G.par i ∉ G.cone i := by
  cases h with
  | join ha _ hd hp =>
    subst i
    have hn := disjoint_right.mp hd (apex_mem r)
    have hout := G.parent (apex r) (by
      intro he
      rw [he, G.par_root] at hp
      exact hn (he.symm ▸ hp))
    exact ⟨ha.avoids hn (fun h => hout (ha.inside h hp)), hout⟩

private theorem graft_away (hn : i ∉ r.leafSet) : graft i a r = r := by
  induction r with
  | leaf v =>
    rw [leafSet_leaf, mem_singleton] at hn
    rw [graft, ite_eq_right (Ne.symm hn)]
  | join l r il ir =>
    rw [leafSet_join, mem_union, not_or] at hn
    rw [graft, il hn.1, ir hn.2]

/-- Recover the two inputs of the postponement rule, including their exact supports. -/
theorem exists_graft_p (h : Oriented G (appendSpine a (r :: R))) (hi : apex r = i)
    (hs : ∀ x ∈ r :: R, Side G i true x) :
    ∃ x, Oriented G x ∧ appendSpine a (r :: R) = graft (G.par i) a x ∧
      x.leafSet = insert (G.par i) ((appendSpine a (r :: R)).leafSet ∩ G.cone i) ∧
      apex x = G.par i ∧ a.leafSet = (appendSpine a (r :: R)).leafSet \ G.cone i := by
  obtain ⟨hd, hp⟩ := exterior (oriented_seed (a := .join a r) (R := R) h) hi
  generalize r :: R = L at h hs ⊢
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨.leaf (G.par i), .leaf _, by simp, ?_, rfl, (sdiff_eq_self_of_disjoint hd).symm⟩
    simp [disjoint_iff_inter_eq_empty.mp hd]
  | append_singleton L y ih =>
    simp only [appendSpine_append, appendSpine_cons, appendSpine_nil] at h ⊢
    cases h with
    | join hL hy hdis hpar =>
      obtain ⟨x, ho, he, hx, ha, hout⟩ := ih hL (fun z hz => hs z (List.mem_append_left _ hz))
      have hys : y.leafSet ⊆ G.cone i := hs y (by simp)
      have hpy : G.par i ∉ y.leafSet := fun hm => hp (hys hm)
      refine ⟨.join x y, .join ho hy ?_ ?_, ?_, ?_, ha, ?_⟩
      · rw [hx]
        exact disjoint_insert_left.mpr ⟨hpy, disjoint_of_subset_left inter_subset_left hdis⟩
      · rw [hx]
        by_cases hentry : apex y = i
        · rw [hentry]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr
            ⟨hpar, (G.cut i _ hentry).mpr (hys (apex_mem y))⟩)
      · rw [graft, graft_away hpy, he]
      · rw [leafSet_join, hx, leafSet_join, insert_union, union_inter_distrib_right,
          inter_eq_left.mpr hys]
      · rw [leafSet_join, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hys, union_empty, hout]

/-- An inward spine at a pendant consists of exactly its singleton attachment. -/
theorem pendant_spine (h : Oriented G (appendSpine a (r :: R))) (hi : apex r = i)
    (hp : i ∈ G.pend) (hs : ∀ x ∈ r :: R, Side G i true x) :
    r = .leaf i ∧ R = [] := by
  have only : ∀ x ∈ r :: R, ∀ v ∈ x.leafSet, v = i := by
    intro x hx v hv
    have hsub : x.leafSet ⊆ G.cone i := hs x hx
    rw [G.leaf i hp] at hsub
    exact mem_singleton.mp (hsub hv)
  constructor
  · have hr : Oriented G r := by
      cases oriented_seed (a := .join a r) (R := R) h with
      | join _ hr _ _ => exact hr
    cases hr with
    | leaf v => exact congrArg leaf hi
    | @join l y _ _ hd _ =>
      have he := only (l.join y) List.mem_cons_self (apex y)
        (by rw [leafSet_join]; exact mem_union_right _ (apex_mem y))
      exact (disjoint_left.mp hd (hi ▸ apex_mem l : i ∈ l.leafSet) (he ▸ apex_mem y)).elim
  · cases R with
    | nil => rfl
    | cons y ys =>
      have he := only y (by simp) _ (apex_mem y)
      cases oriented_seed (a := .join (.join a r) y) (R := ys) h with
      | join _ _ hd _ =>
        have him : i ∈ (a.join r).leafSet := by
          rw [leafSet_join]
          exact mem_union_right _ (hi ▸ apex_mem r)
        exact (disjoint_left.mp hd him (he ▸ apex_mem y)).elim

end JoinOrder.TreeClsMT

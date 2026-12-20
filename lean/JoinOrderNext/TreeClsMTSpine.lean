import JoinOrderNext.TreeClsMTLocate
import JoinOrderNext.TreeClsMTState

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {i : V}

variable {t x a r : JoinTree V} {w : List (JoinTree V)}

theorem Oriented.of_subtree (h : Oriented G t) (hx : Subtree x t) : Oriented G x := by
  induction hx with
  | refl => exact h
  | left _ ih => cases h with | join hl _ _ _ => exact ih hl
  | right _ ih => cases h with | join _ hr _ _ => exact ih hr

theorem support_subtree (hx : Subtree x t) : x.leafSet ⊆ t.leafSet := by
  induction hx with
  | refl => exact Subset.refl _
  | left _ ih => rw [leafSet_join]; exact ih.trans subset_union_left
  | right _ ih => rw [leafSet_join]; exact ih.trans subset_union_right

omit [DecidableEq V] in
theorem head_spine (a : JoinTree V) (w : List (JoinTree V)) : apex (appendSpine a w) = apex a := by
  induction w generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

omit [DecidableEq V] in
theorem seed_subtree (a : JoinTree V) (w : List (JoinTree V)) : Subtree a (appendSpine a w) := by
  induction w generalizing a with
  | nil => exact .refl _
  | cons r w ih =>
    have h := ih (.join a r)
    have ht {x y z : JoinTree V} (h : Subtree x y) (k : Subtree y z) : Subtree x z := by
      induction k with
      | refl => exact h
      | left _ ik => exact .left ik
      | right _ ik => exact .right ik
    exact ht (.left (.refl _)) h

theorem spine_grows (ho : Oriented G (appendSpine a w)) (hw : w ≠ []) :
    a.leafSet.card < (appendSpine a w).leafSet.card := by
  cases w with
  | nil => contradiction
  | cons r w =>
    have hs := seed_subtree (.join a r) w
    obtain _ | ⟨hl, hr, hd, hp⟩ := ho.of_subtree hs
    apply lt_of_lt_of_le _ (card_le_card (support_subtree hs))
    rw [leafSet_join, card_union_of_disjoint hd]
    exact Nat.lt_add_of_pos_right (card_pos.mpr ⟨_, apex_mem r⟩)

theorem card_spine (ho : Oriented G (appendSpine a w)) (hw : w ≠ []) :
    1 < (appendSpine a w).leafSet.card := by
  have h : 0 < a.leafSet.card := card_pos.mpr ⟨_, apex_mem a⟩
  exact lt_of_le_of_lt h (spine_grows ho hw)

theorem leaf_of_unique (ho : Oriented G t) (hu : ∀ v ∈ t.leafSet, v = apex t) :
    t = .leaf (apex t) := by
  cases ho with
  | leaf => rfl
  | @join l r hl hr hd _ =>
    have he := hu (apex r) (by rw [leafSet_join]; exact mem_union_right _ (apex_mem _))
    exact False.elim (disjoint_left.mp hd (apex_mem l) (he ▸ apex_mem r))

theorem terminal_outside (ho : Oriented G t) (hi : i ∈ t.leafSet) (hne : i ≠ apex t) :
    apex t ∉ G.cone i := fun h => hne (G.anti h (ho.cone hi))

theorem entrance_of_mem (hs : s.Proper G) (ht : Oriented G t) (ha : apex t = s.t)
    (hl : t.leafSet = s.S) (hi : i ∈ s.S) (hn : i ≠ s.t) (hp : i ∉ G.pend) :
    s.Entrance G i := by
  have hit : i ∈ t.leafSet := hl.symm ▸ hi
  have hnt : i ≠ apex t := ha.symm ▸ hn
  have hno : s.t ∉ G.cone i := ha ▸ terminal_outside ht hit hnt
  have hne : i ≠ G.root := fun h => hno (h.symm ▸ G.all _)
  have hpc := G.parent i hne
  have hdiff := ne_of_mem_of_not_mem (G.self i) hpc
  have hdown := (G.cut (G.par i) _ hdiff).mp (G.self _)
  refine ⟨hi,hp,hno, hl ▸ ht.closed hit hnt, hpc, ?_, ?_⟩
  · intro hm
    rw [G.leaf _ hm] at hdown
    exact hdiff (mem_singleton.mp hdown)
  · exact fun h => hdiff (hs.isolated _ h i hi hdown)

theorem EndAt.ne_apex (h : EndAt t x) (ht : Oriented G t) (hn : x ≠ t) : apex x ≠ apex t := by
  rcases h with rfl | ⟨l,hl⟩
  · contradiction
  obtain _ | ⟨ho,hr,hd,hp⟩ := ht.of_subtree hl
  intro he
  have h1 := ht.cone (support_subtree hl (apex_mem _))
  have h2 := ho.cone hp
  rw [← he] at h1
  have h3 := G.below h1 h2
  have hn : apex x ≠ G.root := by
    intro h
    rw [h,G.par_root] at hp
    exact disjoint_left.mp hd hp (h ▸ apex_mem x)
  exact G.parent _ hn h3

theorem EndAt.large_real (h : EndAt t x) (ho : Oriented G t) (hs : s.Proper G)
    (hl : t.leafSet = s.S) (hc : 1 < x.leafSet.card) : apex x ∉ G.pend ∧ apex x ∉ s.J := by
  have hx := ho.of_subtree h.subtree
  have hnot (hu : ∀ v ∈ x.leafSet, v = apex x) : False := by
    have e := congrArg (fun u : JoinTree V => u.leafSet.card) (leaf_of_unique hx hu)
    simp at e
    omega
  constructor
  · intro hp
    apply hnot
    exact fun v hv => mem_singleton.mp (G.leaf _ hp ▸ hx.cone hv)
  · intro hj
    apply hnot
    exact fun v hv => hs.isolated _ hj v (hl ▸ support_subtree h.subtree hv) (hx.cone hv)

theorem EndAt.pendant (h : EndAt t x) (ho : Oriented G t) (hp : apex x ∈ G.pend) :
    x = .leaf (apex x) := by
  have hx := ho.of_subtree h.subtree
  exact leaf_of_unique hx fun v hv => mem_singleton.mp (G.leaf _ hp ▸ hx.cone hv)

end JoinOrder.TreeClsMT

import JoinOrderNext.TreeClsMTRank

/-!
# Finding the next attachment from an unfinished cone

Above a right child, every step through a right branch adds only exterior
leaves. The first new descendant must therefore arrive on the right of a
left-spine step, and its entire preparation belongs to the cone.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} {s t u : JoinTree V}

private theorem below_trans (hs : Subtree s t) (ht : Subtree t u) : Subtree s u := by
  induction ht with
  | refl => exact hs
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem EndAt.subtree (h : EndAt t s) : Subtree s t := by
  rcases h with rfl | ⟨l, hl⟩
  · exact .refl _
  · exact below_trans (.right (.refl _)) hl

theorem EndAt.nested (hs : EndAt t s) (hu : EndAt s u) : EndAt t u := by
  rcases hu with rfl | ⟨l, hl⟩
  · exact hs
  · exact .inr ⟨l, below_trans hl hs.subtree⟩

theorem start_spine (h : Subtree s t) : ∃ L, EndAt t (appendSpine s L) := by
  induction h with
  | refl => exact ⟨[], .inl rfl⟩
  | @left l r _ ih =>
    obtain ⟨L, he | ⟨p, hp⟩⟩ := ih
    · refine ⟨L ++ [r], .inl ?_⟩
      rw [appendSpine_append, ← he]
      rfl
    · exact ⟨L, .inr ⟨p, .left hp⟩⟩
  | @right l r _ ih =>
    obtain ⟨L, he⟩ := ih
    exact ⟨L, EndAt.nested (.inr ⟨l, .refl _⟩) he⟩

variable [DecidableEq V] {G : Rooted V}

/-- Every active vertex except the top enters as the apex of a right child. -/
theorem Oriented.exists_endAt (ht : Oriented G t) {i : V} (hi : i ∈ t.leafSet)
    (hne : i ≠ apex t) : ∃ s, EndAt t s ∧ apex s = i := by
  suffices ∃ s l, Subtree (.join l s) t ∧ apex s = i by
    obtain ⟨s, l, hs, he⟩ := this
    exact ⟨s, .inr ⟨l, hs⟩, he⟩
  induction ht with
  | leaf => simp_all
  | @join l r _ _ _ _ il ir =>
    rw [leafSet_join] at hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨s, p, hs, he⟩ := il hi hne
      exact ⟨s, p, .left hs, he⟩
    · by_cases he : i = apex r
      · exact ⟨r, l, .refl _, he.symm⟩
      · obtain ⟨s, p, hs, ha⟩ := ir hi he
        exact ⟨s, p, .right hs, ha⟩

/-- The parent edge has been crossed, but no new descendant has entered. -/
private def Waiting (G : Rooted V) (s t : JoinTree V) : Prop :=
  Subtree s t ∧ t.leafSet ∩ G.cone (apex s) = s.leafSet ∧ apex t ∉ G.cone (apex s)

private theorem apex_of_inter (he : t.leafSet ∩ G.cone (apex s) = s.leafSet) :
    apex s ∈ t.leafSet := by
  have hi := apex_mem s
  rw [← he] at hi
  exact (mem_inter.mp hi).1

private theorem through_right {l r : JoinTree V} (ht : Oriented G (.join l r))
    (hs : Subtree s r) (he : r.leafSet ∩ G.cone (apex s) = s.leafSet) :
    Waiting G s (.join l r) := by
  have hi := apex_of_inter he
  have hc : apex s ∈ G.cone (apex l) :=
    ht.cone (by rw [leafSet_join]; exact mem_union_right _ hi)
  cases ht with
  | join hl _ hd _ =>
    have hn := disjoint_right.mp hd hi
    have ha : apex l ∉ G.cone (apex s) := by
      intro h
      exact hn (G.anti hc h ▸ apex_mem l)
    refine ⟨.right hs, ?_, ha⟩
    rw [leafSet_join, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hl.avoids hn ha), empty_union, he]

private theorem first_inward {p : JoinTree V} (ht : Oriented G t)
    (hs : Subtree (.join p s) t) :
    Waiting G s t ∨ ∃ W y, Waiting G s W ∧ Side G (apex s) true y ∧ Subtree (.join W y) t := by
  induction hs with
  | refl =>
    cases ht with
    | join hl hr hd hp =>
      exact .inl (through_right (.join hl hr hd hp) (.refl _) (inter_eq_left.mpr hr.cone))
  | @left l r _ ih =>
    cases ht with
    | join hl hr hd _ =>
      rcases ih hl with ⟨hs, he, ha⟩ | ⟨W, y, hw, hy, hsub⟩
      · by_cases hi : apex r ∈ G.cone (apex s)
        · exact .inr ⟨l, r, ⟨hs, he, ha⟩, hr.inside hi, .refl _⟩
        · have hd' := hr.avoids (disjoint_left.mp hd (apex_of_inter he)) hi
          refine .inl ⟨.left hs, ?_, ha⟩
          rw [leafSet_join, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd',
            union_empty, he]
      · exact .inr ⟨W, y, hw, hy, .left hsub⟩
  | right _ ih =>
    cases ht with
    | join hl hr hd hp =>
      rcases ih hr with ⟨hs, he, _⟩ | ⟨W, y, hw, hy, hsub⟩
      · exact .inl (through_right (.join hl hr hd hp) hs he)
      · exact .inr ⟨W, y, hw, hy, .right hsub⟩

/-- Locate the first inward attachment above an incomplete spine endpoint. -/
theorem locate (ht : Oriented G t) (hs : EndAt t s)
    (hmiss : s.leafSet ≠ t.leafSet ∩ G.cone (apex s)) :
    ∃ W y L, Subtree s W ∧ W.leafSet ∩ G.cone (apex s) = s.leafSet ∧
      apex W ∉ G.cone (apex s) ∧ Side G (apex s) true y ∧
      EndAt t (appendSpine W (y :: L)) ∧ s.leafSet.card < W.leafSet.card := by
  rcases hs with rfl | ⟨p, hp⟩
  · exact (hmiss (inter_eq_left.mpr ht.cone).symm).elim
  rcases first_inward ht hp with ⟨_, he, _⟩ | ⟨W, y, ⟨hs, he, ha⟩, hy, hsub⟩
  · exact (hmiss he.symm).elim
  obtain ⟨L, hend⟩ := start_spine hsub
  refine ⟨W, y, L, hs, he, ha, hy, hend, ?_⟩
  rw [← he]
  exact card_lt_card ((ssubset_iff_of_subset inter_subset_left).mpr
    ⟨_, apex_mem W, fun h => ha (mem_inter.mp h).2⟩)

end JoinOrder.TreeClsMT

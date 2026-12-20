import JoinOrderNext.H3Charges

/-! # Indexing joins by their crossing edges

Choose a crossing label at each join in preorder. Nested joins cannot reuse the
outer label, and disjoint branches have disjoint endpoints. At the root the
number of joins exhausts the labels, so both costs and cherries can be summed
over the edge inventory. -/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] (p : Input n)

private theorem merge_support {L R : Support n} (hd : Disjoint L R)
    (h : HasCrossingEdge p.problem L R) (cl : Coherent L) (cr : Coherent R) :
    Coherent (L ∪ R) ∧ ∃ e, Active e (L ∪ R) ∧ ¬Active e L ∧ ¬Active e R := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hxl := mem_union_left R hx
  have hyr := mem_union_right L hy
  constructor
  · intro P hP
    have pl := cl P fun e he => hP e ⟨mem_union_left _ he.1, mem_union_left _ he.2⟩
    have pr := cr P fun e he => hP e ⟨mem_union_right _ he.1, mem_union_right _ he.2⟩
    have link : P x ↔ P y := by
      rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact hP e ⟨hxl, hyr⟩
      · exact (hP e ⟨hyr, hxl⟩).symm
    have reach : ∀ z ∈ L ∪ R, P z ↔ P x := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ⟨pl z hz x hx, pl x hx z hz⟩
      · exact Iff.trans ⟨pr z hz y hy, pr y hy z hz⟩ link.symm
    exact fun a ha b hb pa => (reach b hb).mpr ((reach a ha).mp pa)
  · rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨e, ⟨hxl, hyr⟩, fun he => disjoint_left.mp hd he.2 hy,
        fun he => disjoint_left.mp hd hx he.1⟩
    · exact ⟨e, ⟨hyr, hxl⟩, fun he => disjoint_left.mp hd he.1 hy,
        fun he => disjoint_left.mp hd hx he.2⟩

/-- Strict nesting excludes the outer crossing edge from the inner support. -/
private def Apart (a b : E n × Support n) : Prop :=
  Disjoint a.2 b.2 ∨ (a.2 ⊆ b.2 ∧ ¬Active b.1 a.2) ∨ (b.2 ⊆ a.2 ∧ ¬Active a.1 b.2)

private structure Listing (T : JoinTree (V n)) (xs : List (E n × Support n)) : Prop where
  root : Coherent T.leafSet
  entry : ∀ a ∈ xs, Active a.1 a.2 ∧ a.2 ⊆ T.leafSet ∧ Coherent a.2 ∧
    ∃ t, Subtree t T ∧ t.leafSet = a.2
  apart : xs.Pairwise Apart
  size : xs.length + 1 = T.leafSet.card
  cost : COut p.problem T = (xs.map fun a => p.problem.card a.2).sum
  count : (QueryGraph.cherries T).length = (xs.map fun a => if a.2.card = 2 then 1 else 0).sum

private theorem list_joins (T : JoinTree (V n)) (ht : On p.problem T.leafSet T) :
    ∃ xs, p.Listing T xs := by
  induction T with
  | leaf v =>
    refine ⟨[], ?_, by simp, by simp, by simp, by simp, by simp [QueryGraph.cherries]⟩
    simp [Coherent]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hleg⟩ := joinChildren ht
    obtain ⟨hcard, hposl, hposr⟩ := legalCard hleg
    obtain ⟨xs, hxs⟩ := ihl hl
    obtain ⟨ys, hys⟩ := ihr hr
    obtain ⟨hc, e, ha, hnl, hnr⟩ :=
      p.merge_support hleg.2.1 hleg.2.2.1 hxs.root hys.root
    refine ⟨(e, l.leafSet ∪ r.leafSet) :: (xs ++ ys), hleg.1 ▸ hc, ?_, ?_, ?_, ?_, ?_⟩
    · intro a h
      rw [JoinTree.leafSet_join]
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨ha, Subset.rfl, hc, _, .refl _, hleg.1.symm⟩
      rcases List.mem_append.mp h with h | h
      · obtain ⟨he, hs, hco, t, ht, heq⟩ := hxs.entry a h
        exact ⟨he, hs.trans subset_union_left, hco, t, .left ht, heq⟩
      · obtain ⟨he, hs, hco, t, ht, heq⟩ := hys.entry a h
        exact ⟨he, hs.trans subset_union_right, hco, t, .right ht, heq⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨hxs.apart, hys.apart, ?_⟩⟩
      · intro a h
        apply Or.inr ∘ Or.inr
        rcases List.mem_append.mp h with h | h
        · have hs := (hxs.entry a h).2.1
          exact ⟨hs.trans subset_union_left, fun he => hnl ⟨hs he.1, hs he.2⟩⟩
        · have hs := (hys.entry a h).2.1
          exact ⟨hs.trans subset_union_right, fun he => hnr ⟨hs he.1, hs he.2⟩⟩
      · intro a ha b hb
        exact Or.inl (hleg.2.1.mono (hxs.entry a ha).2.1 (hys.entry b hb).2.1)
    · rw [List.length_cons, List.length_append, hcard, ← hxs.size, ← hys.size]
      omega
    · rw [COut_join, hxs.cost, hys.cost, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, add_assoc]
    · have hiff : l.leafSet.card = 1 ∧ r.leafSet.card = 1 ↔
          (l.leafSet ∪ r.leafSet).card = 2 := by
        rw [card_union_of_disjoint hleg.2.1]
        omega
      rw [QueryGraph.cherryLength_join hl.2.1 hr.2.1, hxs.count, hys.count, if_congr hiff rfl rfl,
        List.map_cons, List.map_append, List.sum_cons, List.sum_append, add_comm]

private theorem layout_of_apart {s : Sites n} (ha : ∀ e, Active e (s e))
    (hp : ∀ e f, e ≠ f → Apart (e, s e) (f, s f)) : Layout s := by
  have strict {e f} (h : e ≠ f) (hef : Active e (s f)) : s e ⊆ s f ∧ ¬Active f (s e) := by
    rcases hp e f h with hd | hsub | hsub
    · exact (disjoint_left.mp hd (ha e).1 hef.1).elim
    · exact hsub
    · exact (hsub.2 hef).elim
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro e f hef
    by_cases h : e = f
    · exact h ▸ Subset.rfl
    · exact (strict h hef).1
  · intro e f hef hfe
    exact Classical.byContradiction fun h => (strict h hef).2 hfe
  · intro e f hd
    by_cases h : e = f
    · exact Or.inl (h ▸ ha e)
    rcases hp e f h with hdis | hsub | hsub
    · exact (hd hdis).elim
    · exact Or.inl ⟨hsub.1 (ha e).1, hsub.1 (ha e).2⟩
    · exact Or.inr ⟨hsub.1 (ha f).1, hsub.1 (ha f).2⟩

/-- Every valid plan on the three-arm tree has one coherent site per edge,
preserving the entire cost (including the root) and the number of cherries. -/
theorem extract (hc : Fintype.card (E n) + 1 = Fintype.card (V n))
    (T : JoinTree (V n)) (ht : IsValidPlan p.problem T) :
    ∃ s, Layout s ∧ (∀ e, Coherent (s e)) ∧ p.Realized s T := by
  obtain ⟨xs, hx⟩ := p.list_joins T ⟨rfl, ht.1.1, ht.2⟩
  have hn : (xs.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine hx.apart.imp_of_mem ?_
    intro a b ha hb hab he
    have h₁ := (hx.entry a ha).1
    have h₂ := (hx.entry b hb).1
    rw [he] at h₁
    rcases hab with hd | hsub | hsub
    · exact disjoint_left.mp hd h₁.1 h₂.1
    · exact hsub.2 h₁
    · exact hsub.2 (he.symm ▸ h₂)
  have hu : (xs.map Prod.fst).toFinset = univ := by
    apply (card_eq_iff_eq_univ _).mp
    rw [List.toFinset_card_of_nodup hn, List.length_map]
    have h := hx.size
    rw [ht.1.2, card_univ, ← hc] at h
    exact Nat.add_right_cancel h
  have cover : ∀ e, ∃ S, (e, S) ∈ xs := by
    intro e
    have he : e ∈ (xs.map Prod.fst).toFinset := hu.symm ▸ mem_univ e
    obtain ⟨⟨f, S⟩, hm, hf⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    change f = e at hf
    exact ⟨S, hf ▸ hm⟩
  choose s hs using cover
  have reindex {R : Type} [AddCommMonoid R] (f : Support n → R) :
      (xs.map fun a => f a.2).sum = ∑ e, f (s e) := by
    rw [← hu, List.sum_toFinset _ hn, List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun a ha => ?_
    have inj := (List.nodup_map_iff_inj_on (hn.of_map _)).mp hn
    exact congrArg (fun b => f b.2) (inj a ha _ (hs a.1) rfl)
  have mem (e) := hx.entry _ (hs e)
  refine ⟨s, layout_of_apart (fun e => (mem e).1) ?_, fun e => (mem e).2.2.1,
    ht, fun e => (mem e).2.2.2, hx.cost.trans (reindex p.problem.card), ?_⟩
  · have : Std.Symm (Apart (n := n)) := by
      constructor
      intro a b h
      rcases h with hd | hsub | hsub
      · exact Or.inl hd.symm
      · exact Or.inr (Or.inr hsub)
      · exact Or.inr (Or.inl hsub)
    exact fun e f h => hx.apart.forall (hs e) (hs f) (fun he => h (congrArg Prod.fst he))
  · rw [hx.count, reindex (fun S => if S.card = 2 then 1 else 0), sum_boole, Nat.cast_id]

end
end JoinOrder.H3.Input

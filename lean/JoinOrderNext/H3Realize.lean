import JoinOrderNext.H3Charges

/-! # Realizing a laminar layout as a binary join tree

Split a support at one maximal proper site (allowing singleton blocks). Every proper
site lies on one side of the cut. At most one site is left over, so the bound of
one fewer site than vertices propagates, with equality forcing both children to
be saturated and the root to supply a crossing edge.
-/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] (p : Input n)

variable {s : Sites n} {S L R : Support n}

private theorem unique_site (hs : Layout s) {e f : E n} (h : s e = s f) : e = f :=
  hs.sep e f (h ▸ hs.self e) (h.symm ▸ hs.self f)

/-- Choose the side containing the left endpoint if there is a site at the root. -/
private theorem cut (hs : Layout s) (hne : ∀ e : E n, e.left ≠ e.right)
    (hS : 1 < S.card) :
    ∃ L : Support n, L ⊂ S ∧ L.Nonempty ∧
      (∀ f, s f ⊂ S → s f ⊆ L ∨ s f ⊆ S \ L) ∧
      (∀ e, s e = S → HasCrossingEdge p.problem L (S \ L)) := by
  obtain ⟨x, hx, hroot⟩ : ∃ x ∈ S, ∀ e, s e = S → x = e.left := by
    by_cases h : ∃ e, s e = S
    · obtain ⟨e, he⟩ := h
      exact ⟨e.left, he ▸ (hs.self e).1, fun f hf => congrArg E.left
        (unique_site hs (he.trans hf.symm))⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨x, hx, fun e he => (h ⟨e, he⟩).elim⟩
  let blocks := (insert {x} (univ.image s)).filter fun A => A ⊂ S ∧ x ∈ A
  have hsing : ({x} : Support n) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx, fun h => ?_⟩
    rw [← h, card_singleton] at hS
    exact lt_irrefl _ hS
  have hmem : ({x} : Support n) ∈ blocks :=
    mem_filter.mpr ⟨mem_insert_self .., hsing, mem_singleton_self _⟩
  obtain ⟨L, hL, hmax⟩ := exists_max_image blocks Finset.card ⟨_, hmem⟩
  obtain ⟨hkind, hLS, hxL⟩ := mem_filter.mp hL
  simp only [mem_insert, mem_image, mem_univ, true_and] at hkind
  refine ⟨L, hLS, ⟨x, hxL⟩, ?_, ?_⟩
  · intro f hf
    by_cases hd : Disjoint (s f) L
    · exact Or.inr fun v hv => mem_sdiff.mpr ⟨hf.1 hv, disjoint_left.mp hd hv⟩
    left
    have hcomp : s f ⊆ L ∨ L ⊆ s f := by
      rcases hkind with rfl | ⟨g, rfl⟩
      · obtain ⟨v, hv, hvx⟩ := not_disjoint_iff.mp hd
        exact Or.inr (singleton_subset_iff.mpr ((mem_singleton.mp hvx) ▸ hv))
      · exact (hs.lam f g hd).imp (hs.down f g) (hs.down g f)
    rcases hcomp with h | h
    · exact h
    have hcard := hmax (s f) (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image_of_mem s (mem_univ f)), hf, h hxL⟩)
    exact (eq_of_subset_of_card_le h hcard).ge
  · intro e he
    have hl : e.left ∈ L := hroot e he ▸ hxL
    have hr : e.right ∉ L := by
      intro hr
      rcases hkind with rfl | ⟨g, rfl⟩
      · exact hne e ((mem_singleton.mp hl).trans (mem_singleton.mp hr).symm)
      · exact hLS.2 (he ▸ hs.down e g ⟨hl, hr⟩)
    exact ⟨e.left, hl, e.right, mem_sdiff.mpr ⟨he ▸ (hs.self e).2, hr⟩,
      Or.inl ⟨e, rfl, rfl⟩⟩

private def inside (s : Sites n) (S : Support n) :=
  univ.filter fun e => s e ⊆ S

omit [NeZero n] in
private theorem mem_inside {e : E n} : e ∈ inside s S ↔ s e ⊆ S := by
  simp [inside]

private structure RealizedOn (s : Sites n) (S : Support n) (t : JoinTree (V n)) : Prop where
  valid : On p.problem S t
  sites : ∀ e ∈ inside s S, ∃ u, Subtree u t ∧ u.leafSet = s e
  cost : COut p.problem t = ∑ e ∈ inside s S, p.problem.card (s e)
  count : (QueryGraph.cherries t).length = ∑ e ∈ inside s S, if (s e).card = 2 then 1 else 0

private theorem join_realized {l r : JoinTree (V n)} {e : E n}
    (hl : p.RealizedOn s L l) (hr : p.RealizedOn s R r)
    (hu : L ∪ R = S) (hd : Disjoint L R) (hc : HasCrossingEdge p.problem L R)
    (he : s e = S) (hsplit : inside s S = insert e (inside s L ∪ inside s R))
    (hout : e ∉ inside s L ∪ inside s R) (hdis : Disjoint (inside s L) (inside s R)) :
    p.RealizedOn s S (.join l r) := by
  have legal : Legal p.problem S L R := ⟨hu, hd, hc, ⟨l, hl.valid⟩, ⟨r, hr.valid⟩⟩
  have valid := QueryGraph.glue legal hl.valid hr.valid
  refine ⟨valid, ?_, ?_, ?_⟩
  · intro f hf
    rw [hsplit, mem_insert, mem_union] at hf
    rcases hf with rfl | hf | hf
    · exact ⟨_, .refl _, valid.1.trans he.symm⟩
    · obtain ⟨u, hu, heq⟩ := hl.sites f hf
      exact ⟨u, .left hu, heq⟩
    · obtain ⟨u, hu, heq⟩ := hr.sites f hf
      exact ⟨u, .right hu, heq⟩
  · rw [COut_join, hl.valid.1, hr.valid.1, hu, hl.cost, hr.cost, hsplit,
      sum_insert hout, sum_union hdis, he, add_assoc]
  · obtain ⟨hcard, hL, hR⟩ := legalCard legal
    have htwo : (L.card = 1 ∧ R.card = 1) ↔ S.card = 2 := by omega
    rw [QueryGraph.cherryLength_join hl.valid.2.1 hr.valid.2.1, hl.valid.1, hr.valid.1,
      hl.count, hr.count, hsplit, sum_insert hout, sum_union hdis, he, if_congr htwo rfl rfl,
      add_comm]

/-- Each nonempty support has at most `|S| - 1` internal sites. Equality rules out
a missing root, and forces equality for both sides of the cut. -/
private theorem saturation (hs : Layout s) (hne : ∀ e : E n, e.left ≠ e.right)
    (hS : S.Nonempty) :
    (inside s S).card < S.card ∧
      ((inside s S).card + 1 = S.card → ∃ t, p.RealizedOn s S t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsmall : S.card ≤ 1
    · have hempty : inside s S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h
        have hsub := mem_inside.mp h
        exact hne e (card_le_one_iff.mp hsmall (hsub (hs.self e).1) (hsub (hs.self e).2))
      obtain ⟨x, rfl⟩ := card_eq_one.mp (le_antisymm hsmall (card_pos.mpr hS))
      refine ⟨by simp [hempty], fun _ => ⟨.leaf x, ?_, ?_, ?_, ?_⟩⟩ <;>
        simp [On, NoCrossProducts, hempty, QueryGraph.cherries]
    obtain ⟨L, hLS, hL, hproper, hcross⟩ := cut p hs hne (lt_of_not_ge hsmall)
    let R := S \ L
    have hRS : R ⊂ S := sdiff_ssubset hLS.1 hL
    have hR : R.Nonempty := by
      obtain ⟨x, hx, hn⟩ := exists_of_ssubset hLS
      exact ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
    have hu : L ∪ R = S := union_sdiff_of_subset hLS.1
    have hd : Disjoint L R := disjoint_sdiff
    have hdis : Disjoint (inside s L) (inside s R) := by
      refine disjoint_left.mpr fun e hl hr => ?_
      exact disjoint_left.mp hd (mem_inside.mp hl (hs.self e).1) (mem_inside.mp hr (hs.self e).1)
    obtain ⟨hleft, buildL⟩ := ih L hLS hL
    obtain ⟨hright, buildR⟩ := ih R hRS hR
    have hcard : S.card = L.card + R.card := hu ▸ card_union_of_disjoint hd
    have hsum := card_union_of_disjoint hdis
    have covered (f : E n) : f ∈ inside s S ↔ s f = S ∨ f ∈ inside s L ∪ inside s R := by
      rw [mem_union, mem_inside, mem_inside, mem_inside]
      constructor
      · intro hf
        exact eq_or_ne (s f) S |>.imp_right fun hn =>
          hproper f (Finset.ssubset_iff_subset_ne.mpr ⟨hf, hn⟩)
      · rintro (he | h | h)
        · exact he.subset
        · exact h.trans hLS.1
        · exact h.trans hRS.1
    by_cases hroot : ∃ e, s e = S
    · obtain ⟨e, he⟩ := hroot
      have hsplit : inside s S = insert e (inside s L ∪ inside s R) := by
        ext f
        rw [covered, mem_insert]
        exact or_congr ⟨fun h => unique_site hs (h.trans he.symm), fun h => h ▸ he⟩ Iff.rfl
      have hout : e ∉ inside s L ∪ inside s R := by
        rw [mem_union, mem_inside, mem_inside, he]
        exact not_or.mpr ⟨hLS.2, hRS.2⟩
      have htotal := congrArg Finset.card hsplit
      rw [card_insert_of_notMem hout] at htotal
      refine ⟨by omega, fun hfull => ?_⟩
      obtain ⟨l, hl⟩ := buildL (by omega)
      obtain ⟨r, hr⟩ := buildR (by omega)
      exact ⟨_, join_realized p hl hr hu hd (hcross e he) he hsplit hout hdis⟩
    · have hsub : inside s S ⊆ inside s L ∪ inside s R := fun f hf =>
        ((covered f).mp hf).resolve_left fun he => hroot ⟨f, he⟩
      have := card_le_card hsub
      exact ⟨by omega, fun _ => by omega⟩

/-- A layout with one fewer site than vertices and distinct edge endpoints realizes
a valid tree with exactly its prescribed supports, cost, and cherry count. -/
theorem realize (hc : Fintype.card (E n) + 1 = Fintype.card (V n))
    (hne : ∀ e : E n, e.left ≠ e.right) (s : Sites n) (hs : Layout s) :
    ∃ T, p.Realized s T := by
  have hall : inside s univ = univ := by simp [inside]
  have hfull : (inside s univ).card + 1 = (univ : Support n).card := by
    rw [hall, card_univ, card_univ, hc]
  obtain ⟨t, ht⟩ := (saturation p hs hne ⟨_, mem_univ (V.hub : V n)⟩).2 hfull
  refine ⟨t, on_univ_iff_valid.mp ht.valid, ?_, ?_, ?_⟩
  · exact fun e => ht.sites e (mem_inside.mpr (subset_univ _))
  · simpa only [bill, hall] using ht.cost
  · rw [ht.count, hall, card_filter]

end
end JoinOrder.H3.Input

import JoinOrderNext.CherryHub
import JoinOrderNext.CherrySeeds

/-! # The topology of hub replacement and its forced seed -/

namespace JoinOrder.CherryUniqueness

open Finset QueryGraph StrongHardnessComplete SimpleGraph
noncomputable section
open scoped Classical Sym2

variable {A : Type} [Fintype A] [DecidableEq A]
variable (u : ThreePartitionInstance) (W : SimpleGraph A) (o : A)

private def coreEmbedding : W ↪g queryGraph (expanded u W o) where
  toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
  map_rel_iff' := by
    intro a b
    change (Sum.inl a ≠ (Sum.inl b : HubV A u) ∧ (W.Adj a b ∨ W.Adj b a)) ↔ W.Adj a b
    exact ⟨fun h => h.2.elim id Adj.symm, fun h => ⟨fun e => h.ne (Sum.inl.inj e), Or.inl h⟩⟩

def coreIso : W ≃g (queryGraph (expanded u W o)).induce (↑(core A u) : Set (HubV A u)) := by
  have h : (↑(core A u) : Set (HubV A u)) = Set.range (coreEmbedding u W o) := by
    ext x; simp [core, coreEmbedding]
  rw [h]
  exact (coreEmbedding u W o).isoInduceRange

theorem core_card : (core A u).card = Fintype.card A := by
  rw [core, card_image_of_injective _ Sum.inl_injective, card_univ]

theorem core_connected (hW : W.IsTree) : ConnectedOn (expanded u W o) (core A u) :=
  ((coreIso u W o).isTree_iff.mp hW).connected

private theorem expanded_connected (hW : W.IsTree) : (queryGraph (expanded u W o)).Connected := by
  let G := queryGraph (expanded u W o)
  have midReach (e : Leg u.n) : G.Adj (.inl o) (.inr (e, false)) :=
    ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
  have tipReach (e : Leg u.n) : G.Adj (.inr (e, false)) (.inr (e, true)) :=
    ⟨by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have root : ∀ x, G.Reachable (.inl o) x := by
    rintro (a | ⟨e, _ | _⟩)
    · exact (hW.connected o a).map (coreEmbedding u W o).toHom
    · exact (midReach e).reachable
    · exact (midReach e).reachable.trans (tipReach e).reachable
  exact @SimpleGraph.Connected.mk _ _ (fun x y => (root x).symm.trans (root y)) ⟨.inl o⟩

private def legEdge : Leg u.n × Bool → Sym2 (HubV A u)
  | (e, false) => s(.inl o, .inr (e, false))
  | (e, true) => s(.inr (e, false), .inr (e, true))

theorem expanded_tree (hW : W.IsTree) : (queryGraph (expanded u W o)).IsTree := by
  have hc := expanded_connected u W o hW
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let G := queryGraph (expanded u W o)
  let E := W.edgeFinset.image (Sym2.map (Sum.inl : A → HubV A u))
  let L := univ.image (legEdge u o)
  have incl (x y) (h : hubAdj u W o x y) : s(x, y) ∈ E ∪ L := by
    rcases x with (a | ⟨e, b⟩) <;> rcases y with (c | ⟨d, k⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨s(a, c), mem_edgeFinset.mpr h, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨(d, false), mem_univ _, rfl⟩)
    · exact False.elim h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨(e, true), mem_univ _, rfl⟩)
  have he : G.edgeFinset ⊆ E ∪ L := by
    intro e ha
    induction e using Sym2.ind with
    | _ x y =>
      rcases (show G.Adj x y from mem_edgeFinset.mp ha).2 with h | h
      · exact incl x y h
      · rw [Sym2.eq_swap]; exact incl y x h
  have hle : G.edgeFinset.card ≤ W.edgeFinset.card + Fintype.card (Leg u.n × Bool) :=
    (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans_eq card_univ)))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    show Fintype.card (HubV A u) = _ from Fintype.card_sum, ← hW.card_edgeFinset]
  change G.edgeFinset.card + 1 ≤ _
  omega

/-- Component labels after deleting the distinguished vertex. We do not need to
distinguish the different components of the remaining witness. -/
private def branch : HubV A u → Option (Leg u.n)
  | .inl _ => none
  | .inr (e, _) => some e

private theorem branch_const {S : Finset (HubV A u)} (hc : ConnectedOn (expanded u W o) S)
    (hn : Sum.inl o ∉ S) {x y} (hx : x ∈ S) (hy : y ∈ S) : branch u x = branch u y := by
  let G := (queryGraph (expanded u W o)).induce (↑S : Set (HubV A u))
  have dir (a b) (ha : a ∈ S) (he : hubAdj u W o a b) : branch u a = branch u b := by
    rcases a with (c | ⟨e, k⟩) <;> rcases b with (d | ⟨f, j⟩)
    · rfl
    · exact (hn (he.1 ▸ ha)).elim
    · exact False.elim he
    · exact congrArg some he.1
  have along {a b} (w : G.Walk a b) : branch u a.val = branch u b.val := by
    induction w with
    | nil => rfl
    | @cons a b c e _ ih =>
      apply Eq.trans _ ih
      exact e.2.elim (dir _ _ a.property) (fun h => (dir _ _ b.property h).symm)
  obtain ⟨w⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact along w

variable {P : TreeProperty} {S : Finset (HubV A u)}

theorem witness_hits (hw : LeastWitness P W) (hn : ¬EdgeCase P)
    (hc : ConnectedOn (expanded u W o) S) (h : Holds (expanded u W o) P S) :
    Sum.inl o ∈ S := by
  have ht := expanded_tree u W o hw.tree
  have hmin : Fintype.card A ≤ S.card := by
    simpa using hw.least ⟨hc, ht.isAcyclic.induce _⟩ h
  have hk := three_le_of_not_edge hn hw.tree hw.positive
  by_contra ho
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  rcases v with (a | ⟨e, b⟩)
  · have hs : S ⊂ core A u := by
      refine ⟨?_, fun hsub => ho (hsub (by simp [core]))⟩
      rintro (c | ⟨d, k⟩) hx
      · simp [core]
      · have := branch_const u W o hc ho hv hx
        contradiction
    have := card_lt_card hs
    rw [core_card] at this
    omega
  · have hs : S ⊆ {Sum.inr (e, false), Sum.inr (e, true)} := by
      intro w hw
      have he := branch_const u W o hc ho hv hw
      rcases w with (c | ⟨d, k⟩)
      · contradiction
      · have hleg : e = d := Option.some.inj he
        cases k <;> simp [hleg]
    have := (card_le_card hs).trans card_le_two
    omega

theorem core_holds (hw : LeastWitness P W) : Holds (expanded u W o) P (core A u) :=
  (P.iso_inv (coreIso u W o)).mp hw.positive

/-- Neither a price hypothesis nor a restriction to optimal plans is needed. -/
theorem all_plans_one_seed (hw : LeastWitness P W) (hn : ¬EdgeCase P)
    {t : JoinTree (HubV A u)} (ht : IsValidPlan (expanded u W o) t) :
    seedCount (expanded u W o) P t = 1 := by
  have hg := expanded_tree u W o hw.tree
  have hfull := holds_mono hg (core_connected u W o hw.tree)
    (connected_support ht.1.1 ht.2) (by rw [ht.1.2]; exact subset_univ _) (core_holds u W o hw)
  rw [anchored_count hg (.inl o) (fun _ hs => witness_hits u W o hw hn
    (connected_support hs.2.1 hs.2.2)) ⟨rfl, ht.1.1, ht.2⟩, ite_eq_left hfull]

theorem core_unique_seed (hw : LeastWitness P W) (hn : ¬EdgeCase P)
    {t : JoinTree (HubV A u)} (ht : IsValidPlan (expanded u W o) t)
    (hs : HasSupport t (core A u)) :
    ∃ s, s.leafSet = core A u ∧ IsSeed (expanded u W o) P t s ∧
      ∀ w, IsSeed (expanded u W o) P t w → w = s := by
  obtain ⟨s, hs, he⟩ := hs
  have seed : IsSeed (expanded u W o) P t s := by
    refine ⟨hs, by rw [he]; exact core_holds u W o hw, ?_⟩
    rintro l r rfl
    have hsOn : On (expanded u W o) (core A u) (.join l r) :=
      ⟨he, subtree_nodup hs ht.1.1, subtree_noCrossProducts hs ht.2⟩
    obtain ⟨hl, hr, hsplit⟩ := joinChildren hsOn
    obtain ⟨hcard, h₁, h₂⟩ := legalCard hsplit
    rw [core_card] at hcard
    have hsmall {z : JoinTree (HubV A u)} (hz : On (expanded u W o) z.leafSet z)
        (hlt : z.leafSet.card < Fintype.card A) : ¬Holds (expanded u W o) P z.leafSet := by
      intro hzP
      have h := hw.least ⟨connected_support hz.2.1 hz.2.2,
        (expanded_tree u W o hw.tree).isAcyclic.induce _⟩ hzP
      exact hlt.not_ge (by simpa using h)
    exact ⟨hsmall hl (by omega), hsmall hr (by omega)⟩
  exact ⟨s, he, seed, fun _ hw' => seed_unique (all_plans_one_seed u W o hw hn ht).le hw' seed⟩

private def covered (A : Type) [Fintype A] [DecidableEq A] (I : Finset (Leg u.n)) :
    Finset (HubV A u) := univ.filter fun x => match x with
  | .inl _ => True
  | .inr (e, _) => e ∈ I

/-- All two-vertex legs can be prejoined simultaneously, even with a prescribed
internal plan for the core. -/
theorem many_cherries {b : JoinTree (HubV A u)} (hb : On (expanded u W o) (core A u) b) :
    ∃ t, IsValidPlan (expanded u W o) t ∧ Subtree b t ∧ u.n ^ 2 ≤ (cherries t).length := by
  have aux (I : Finset (Leg u.n)) : ∃ t, On (expanded u W o) (covered u A I) t ∧
      Subtree b t ∧ I.card ≤ (cherries t).length := by
    induction I using Finset.induction_on with
    | empty =>
      have he : covered u A ∅ = core A u := by
        ext (a | ⟨e, j⟩) <;> simp [covered, core]
      exact ⟨b, he.symm ▸ hb, .refl _, Nat.zero_le _⟩
    | @insert e I he ih =>
      obtain ⟨t, ht, hs, hc⟩ := ih
      let x : HubV A u := .inr (e, false)
      let y : HubV A u := .inr (e, true)
      let pair := JoinTree.join (.leaf x) (.leaf y)
      have hp : On (expanded u W o) {x, y} pair := by
        refine ⟨by simp [pair], by simp [pair, x, y], ⟨?_, trivial, trivial⟩⟩
        exact ⟨x, by simp, y, by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      have legal : Legal (expanded u W o) (covered u A (insert e I)) (covered u A I) {x, y} := by
        refine ⟨?_, ?_, ⟨.inl o, by simp [covered], x, by simp, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨t, ht⟩, ⟨pair, hp⟩⟩
        · ext (a | ⟨d, _ | _⟩) <;> simp [covered, x, y]
        · rw [Finset.disjoint_left]
          intro z hz h
          rcases mem_insert.mp h with rfl | hz'
          · simp [x, covered, he] at hz
          · obtain rfl := mem_singleton.mp hz'
            simp [y, covered, he] at hz
      refine ⟨.join t pair, glue legal ht hp, .left hs, ?_⟩
      have hp1 : (cherries pair).length = 1 := rfl
      rw [cherryLength_join ht.2.1 hp.2.1, hp1, card_insert_of_notMem he]
      omega
  obtain ⟨t, ht, hs, hc⟩ := aux univ
  have hu : covered u A univ = univ := by
    ext (a | ⟨e, j⟩) <;> simp [covered]
  rw [hu] at ht
  exact ⟨t, on_univ_iff_valid.mp ht, hs, by simpa [Leg, pow_two] using hc⟩

end
end JoinOrder.CherryUniqueness

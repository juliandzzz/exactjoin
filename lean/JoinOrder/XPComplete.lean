import JoinOrder.XPBounds
import JoinOrder.LeafQuotient

/-!
Theorem 3.4: exact join optimization parameterized by tree matching number
or by affordable matching budget plus cycle rank. The computational path uses
only the adjacency test and the supplied rational factors. In particular it
does not ask for a spanning tree, a matching oracle or an incumbent plan.
-/

namespace JoinOrder.XPComplete

open SimpleGraph Finset QueryGraph XPBounds LeafQuotient

variable {V : Type*} [Fintype V] [DecidableEq V]

section ForestMatching

/-- A matching of ambient edges whose endpoints are active. -/
def MatchingOn (G : SimpleGraph V) (S : Finset V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ e = {a, b}) ∧
  (↑M : Set (Finset V)).PairwiseDisjoint id

/-- A cover of the edges with both endpoints in `S`. -/
def CoverOn (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ S → b ∈ S → G.Adj a b → a ∈ A ∨ b ∈ A

variable {G : SimpleGraph V} {S A : Finset V} {M : Finset (Finset V)}

omit [Fintype V] in
/-- Choosing one covered endpoint per edge gives an injection into the cover. -/
theorem MatchingOn.card_le_cover (hM : MatchingOn G S M) (hA : CoverOn G S A) :
    M.card ≤ A.card := by
  have hit : ∀ e : M, ∃ a : A, a.val ∈ e.val := by
    intro e
    obtain ⟨a, ha, b, hb, hab, he⟩ := hM.1 e e.property
    rw [he]
    rcases hA ha hb hab with h | h
    · exact ⟨⟨a, h⟩, by simp⟩
    · exact ⟨⟨b, h⟩, by simp⟩
  choose f hf using hit
  apply Finset.card_le_card_of_injective (f := f)
  intro e d hed
  apply Subtype.ext
  by_contra hne
  have hd : Disjoint e.val d.val := hM.2 e.property d.property hne
  exact Finset.disjoint_left.mp hd (hf e) (by rw [hed]; exact hf d)

/-- Take a leaf in a component containing an edge, ignoring isolated vertices. -/
private theorem forest_leaf {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) {x y : W} (hxy : H.Adj x y) :
    ∃ v u, H.Adj v u ∧ ∀ w, H.Adj v w → w = u := by
  classical
  let C := H.connectedComponentMk x
  have hx : x ∈ C.supp := (C.mem_supp_iff x).mpr rfl
  have hy : y ∈ C.supp := (C.mem_supp_congr_adj hxy).mp hx
  let : Nontrivial C.supp :=
    ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv⟩ := (hH.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hvu, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v.val, u.val, hvu, fun w hw => ?_⟩
  have hwC := (C.mem_supp_congr_adj hw).mp v.property
  exact congrArg Subtype.val (hu ⟨w, hwC⟩ hw)

omit [Fintype V] in
private theorem MatchingOn.insert_edge {v u : V} (hM : MatchingOn G (S \ {v, u}) M)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : G.Adj v u) :
    MatchingOn G S (insert {v, u} M) ∧ ({v, u} : Finset V) ∉ M := by
  have hd : ∀ e ∈ M, Disjoint ({v, u} : Finset V) e := by
    intro e he
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hM.1 e he
    apply Finset.disjoint_right.mpr
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_sdiff.mp ha).2
    · exact mem_singleton.mp hx ▸ (mem_sdiff.mp hb).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨v, hv, u, hu, hvu, rfl⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hM.1 e he
    exact ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, hab, rfl⟩
  · rw [coe_insert]
    exact hM.2.insert fun e he _ => hd e he
  · intro h
    exact Finset.disjoint_left.mp (hd _ h) (mem_insert_self _ _) (mem_insert_self _ _)

omit [Fintype V] in
private theorem CoverOn.insert_neighbor {v u : V} (hA : CoverOn G (S \ {v, u}) A)
    (leaf : ∀ w ∈ S, G.Adj v w → w = u) : CoverOn G S (insert u A) := by
  intro a b ha hb hab
  by_cases hau : a = u
  · exact .inl (mem_insert.mpr (.inl hau))
  by_cases hbu : b = u
  · exact .inr (mem_insert.mpr (.inl hbu))
  have hav : a ≠ v := fun h => hbu (leaf b hb (h ▸ hab))
  have hbv : b ≠ v := fun h => hau (leaf a ha (h ▸ hab.symm))
  have ha' : a ∈ S \ {v, u} := mem_sdiff.mpr ⟨ha, by simp [hav, hau]⟩
  have hb' : b ∈ S \ {v, u} := mem_sdiff.mpr ⟨hb, by simp [hbv, hbu]⟩
  exact (hA ha' hb' hab).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·)

omit [Fintype V] in
/-- König certificates on an active set. Each leaf step adds one edge to
the matching and the leaf’s neighbor to the cover. -/
theorem forest_matching_cover_on (hG : G.IsAcyclic) (S : Finset V) :
    ∃ (M : Finset (Finset V)) (A : Finset V),
      MatchingOn G S M ∧ A ⊆ S ∧ CoverOn G S A ∧ M.card = A.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x y, (G.induce (↑S : Set V)).Adj x y
    · obtain ⟨x, y, hxy⟩ := h
      obtain ⟨v, u, hvu, hu⟩ := forest_leaf (hG.induce _) hxy
      have hsub : ({v.val, u.val} : Finset V) ⊆ S :=
        insert_subset v.property (singleton_subset_iff.mpr u.property)
      obtain ⟨M, A, hM, hA, hc, heq⟩ := ih _ (sdiff_ssubset hsub (by simp))
      obtain ⟨hm, hnew⟩ := hM.insert_edge v.property u.property hvu
      have hleaf : ∀ w ∈ S, G.Adj v.val w → w = u.val :=
        fun w hw hvw => congrArg Subtype.val (hu ⟨w, hw⟩ hvw)
      have huA : u.val ∉ A := fun ha => (mem_sdiff.mp (hA ha)).2 (by simp)
      refine ⟨_, _, hm, insert_subset u.property (hA.trans sdiff_subset),
        hc.insert_neighbor hleaf, ?_⟩
      rw [card_insert_of_notMem hnew, card_insert_of_notMem huA, heq]
    · refine ⟨∅, ∅, by simp [MatchingOn], empty_subset _, ?_, rfl⟩
      intro a b ha hb hab
      exact (h ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩).elim

/-- Maximum cardinality of a matching in `G`. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter (MatchingOn G univ)).sup Finset.card

theorem matchingNumber_le_iff {n : ℕ} :
    matchingNumber G ≤ n ↔ ∀ M, MatchingOn G univ M → M.card ≤ n := by
  classical
  simp [matchingNumber, Finset.sup_le_iff]

theorem MatchingOn.card_le_matchingNumber (hM : MatchingOn G univ M) :
    M.card ≤ matchingNumber G :=
  matchingNumber_le_iff.mp le_rfl M hM

theorem exists_max_matching (G : SimpleGraph V) :
    ∃ M, MatchingOn G univ M ∧ M.card = matchingNumber G := by
  classical
  have h : (univ.filter (MatchingOn G univ)).Nonempty := ⟨∅, by simp [MatchingOn]⟩
  obtain ⟨M, hM, heq⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨M, (mem_filter.mp hM).2, heq.symm⟩

/-- The natural-number form of Mathlib’s vertex cover number for finite graphs. -/
noncomputable def minVertexCoverSize (G : SimpleGraph V) [Finite V] : ℕ := G.vertexCoverNum.toNat

omit [DecidableEq V] in
theorem exists_min_vertex_cover (G : SimpleGraph V) :
    ∃ A : Finset V, G.IsVertexCover ↑A ∧ A.card = minVertexCoverSize G := by
  classical
  obtain ⟨A, hA, hc⟩ := G.vertexCoverNum_exists
  refine ⟨A.toFinset, by simpa using hc, ?_⟩
  rw [minVertexCoverSize, ← hA, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast]

omit [DecidableEq V] in
theorem minVertexCoverSize_le (hc : G.IsVertexCover ↑A) : minVertexCoverSize G ≤ A.card := by
  apply ENat.toNat_le_of_le_natCast
  rw [← Set.encard_coe_eq_coe_finsetCard]
  exact hc.vertexCoverNum_le

theorem matchingNumber_le_minVertexCoverSize (G : SimpleGraph V) :
    matchingNumber G ≤ minVertexCoverSize G := by
  obtain ⟨A, hc, heq⟩ := exists_min_vertex_cover G
  refine matchingNumber_le_iff.mpr fun M hM => ?_
  exact (hM.card_le_cover (A := A) (fun _ _ _ _ hab => hc hab)).trans_eq heq

theorem forest_matching_cover (hG : G.IsAcyclic) :
    ∃ (M : Finset (Finset V)) (A : Finset V),
      MatchingOn G univ M ∧ G.IsVertexCover ↑A ∧ M.card = A.card := by
  obtain ⟨M, A, hM, _, hc, heq⟩ := forest_matching_cover_on hG univ
  exact ⟨M, A, hM, fun _ _ hab => hc (mem_univ _) (mem_univ _) hab, heq⟩

/-- König’s equality for forests. -/
theorem minVertexCoverSize_eq_matchingNumber (hG : G.IsAcyclic) :
    minVertexCoverSize G = matchingNumber G := by
  obtain ⟨M, A, hM, hc, heq⟩ := forest_matching_cover hG
  refine le_antisymm ?_ (matchingNumber_le_minVertexCoverSize G)
  exact (minVertexCoverSize_le hc).trans (heq ▸ hM.card_le_matchingNumber)

theorem tree_nonLeaves_le_two_nu [DecidableRel G.Adj] (hG : G.IsTree)
    (hn : 3 ≤ Fintype.card V) : (nonLeaves G).card ≤ 2 * matchingNumber G - 1 := by
  obtain ⟨A, hc, heq⟩ := exists_min_vertex_cover G
  rw [← minVertexCoverSize_eq_matchingNumber hG.isAcyclic, ← heq]
  exact tree_nonLeaves_bound hG hn A hc

end ForestMatching

def EdgeDominating (p : Problem V) : Prop :=
  ∀ S e : Finset V, ((queryGraph p).induce (↑S : Set V)).Connected →
    EdgeWithin p S e → p.card e ≤ p.card S

section PlanWitness

/-- An edge is charged to a distinct internal join that contains its endpoints. -/
def Assignment (p : Problem V) (E : Finset (Finset V)) (P : JoinTree V → Prop) : Prop :=
  ∃ f : Finset V → JoinTree V, Set.InjOn f ↑E ∧ ∀ e ∈ E,
    P (f e) ∧ (∃ l r, f e = .join l r) ∧ EdgeWithin p (f e).leafSet e

private theorem Assignment.mono {p : Problem V} {E F : Finset (Finset V)}
    {P : JoinTree V → Prop} (h : Assignment p E P) (hs : F ⊆ E) : Assignment p F P := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf.mono hs, fun e hm => he e (hs hm)⟩

omit [Fintype V] in
private theorem subtree_support {s t : JoinTree V} (h : Subtree s t) : s.leafSet ⊆ t.leafSet := by
  induction h with
  | refl => exact Subset.rfl
  | left _ ih => rw [JoinTree.leafSet_join]; exact ih.trans subset_union_left
  | right _ ih => rw [JoinTree.leafSet_join]; exact ih.trans subset_union_right

private theorem Assignment.merge {p : Problem V} {L R : Finset (Finset V)} {l r : JoinTree V}
    (hl : Assignment p L (Subtree · l)) (hr : Assignment p R (Subtree · r))
    (hd : Disjoint l.leafSet r.leafSet) :
    Assignment p (L ∪ R) (ProperSubtree · (.join l r)) := by
  obtain ⟨f, hf, hfl⟩ := hl
  obtain ⟨g, hg, hgr⟩ := hr
  have hne (e d) (he : e ∈ L) (hd' : d ∈ R) : f e ≠ g d := by
    intro heq
    obtain ⟨x, hx⟩ := leafSet_nonempty (f e)
    exact disjoint_left.mp hd (subtree_support (hfl e he).1 hx)
      (subtree_support (hgr d hd').1 (heq ▸ hx))
  refine ⟨fun e => if e ∈ L then f e else g e, ?_, ?_⟩
  · intro e he d hd' heq
    have heR : e ∉ L → e ∈ R := (mem_union.mp he).resolve_left
    have hdR : d ∉ L → d ∈ R := (mem_union.mp hd').resolve_left
    dsimp only at heq
    split at heq <;> split at heq
    · exact hf ‹e ∈ L› ‹d ∈ L› heq
    · exact (hne _ _ ‹e ∈ L› (hdR ‹_›) heq).elim
    · exact (hne _ _ ‹d ∈ L› (heR ‹_›) heq.symm).elim
    · exact hg (heR ‹_›) (hdR ‹_›) heq
  · intro e he
    dsimp only
    split
    next h => exact ⟨Or.inl (hfl e h).1, (hfl e h).2⟩
    next h =>
      have hh := hgr e ((mem_union.mp he).resolve_left h)
      exact ⟨Or.inr hh.1, hh.2⟩

private theorem Assignment.withRoot {p : Problem V} {E : Finset (Finset V)} {l r : JoinTree V}
    (h : Assignment p E (ProperSubtree · (.join l r)))
    (hd : Disjoint l.leafSet r.leafSet) {a b : V} (ha : a ∈ l.leafSet) (hb : b ∈ r.leafSet)
    (hab : (queryGraph p).Adj a b) :
    Assignment p (insert {a, b} E) (Subtree · (.join l r)) := by
  obtain ⟨f, hf, he⟩ := h
  have hn (e) (hem : e ∈ E) : f e ≠ .join l r := by
    intro heq
    have hs := (he e hem).1
    rw [heq, ProperSubtree] at hs
    rcases hs with h | h
    · have hsub := subtree_support h
      rw [JoinTree.leafSet_join] at hsub
      exact disjoint_left.mp hd (hsub (mem_union_right _ hb)) hb
    · have hsub := subtree_support h
      rw [JoinTree.leafSet_join] at hsub
      exact disjoint_left.mp hd ha (hsub (mem_union_left _ ha))
  refine ⟨fun e => if e = {a, b} then .join l r else f e, ?_, ?_⟩
  · intro e he d hd heq
    have hem := (mem_insert.mp he).resolve_left
    have hdm := (mem_insert.mp hd).resolve_left
    dsimp only at heq
    split at heq <;> split at heq
    · exact Eq.trans ‹e = _› (Eq.symm ‹d = _›)
    · exact (hn _ (hdm ‹_›) heq.symm).elim
    · exact (hn _ (hem ‹_›) heq).elim
    · exact hf (hem ‹_›) (hdm ‹_›) heq
  · intro e hem
    dsimp only
    split
    next h =>
      refine ⟨.refl _, ⟨_, _, rfl⟩, ?_⟩
      rw [JoinTree.leafSet_join]
      exact ⟨a, mem_union_left _ ha, b, mem_union_right _ hb, hab.1, hab.2, h⟩
    next h =>
      have hh := he e ((mem_insert.mp hem).resolve_left h)
      exact ⟨Or.elim hh.1 Subtree.left Subtree.right, hh.2⟩

private def selectedGraph (p : Problem V) (E : Finset (Finset V)) : SimpleGraph V where
  Adj x y := (queryGraph p).Adj x y ∧ {x, y} ∈ E
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem selectedGraph_mono {p : Problem V} {E F : Finset (Finset V)}
    (h : E ⊆ F) : selectedGraph p E ≤ selectedGraph p F :=
  fun _ _ adj => ⟨adj.1, h adj.2⟩

private theorem selectedGraph_tree {p : Problem V} {E : Finset (Finset V)}
    (hc : (selectedGraph p E).Connected) (hsize : E.card + 1 ≤ Fintype.card V) :
    (selectedGraph p E).IsTree := by
  classical
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  refine le_trans (Nat.add_le_add_right ?_ 1) hsize
  refine card_le_card_of_injOn Sym2.toFinset ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq]
      exact ((selectedGraph p E).mem_edgeSet.mp (mem_edgeFinset.mp he)).2
  · intro e _ f _ hef
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hef]

/-- The oriented bridge exposes exactly the two root subplans. -/
def RootSplit (W : SimpleGraph V) (a b : V) (t : JoinTree V) : Prop :=
  ∃ l r, t = .join l r ∧ side W a b = l.leafSet ∧ side W b a = r.leafSet

private theorem left_reach {p : Problem V} {L E : Finset (Finset V)} {l : JoinTree V}
    {a b : V} (h : Assignment p L (Subtree · l)) (hle : L ⊆ E) (hb : b ∉ l.leafSet)
    (hr : ∀ x ∈ l.leafSet, ∀ y ∈ l.leafSet, (selectedGraph p L).Reachable x y)
    (ha : a ∈ l.leafSet) : l.leafSet ⊆ side (selectedGraph p E) a b := by
  obtain ⟨f, _, hf⟩ := h
  have hsub : selectedGraph p L ≤ (selectedGraph p E).deleteEdges {s(a, b)} := by
    intro x y hxy
    refine deleteEdges_adj.mpr ⟨selectedGraph_mono hle hxy, ?_⟩
    intro he
    have hem := hf {x, y} hxy.2
    apply hb
    apply subtree_support hem.1
    apply hem.2.2.subset
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp
  exact fun x hx => mem_side.mpr ((hr x hx a ha).mono hsub)

/-- One crossing edge per join. For use below a parent we charge every edge;
at the root we instead keep its full output charge and omit its crossing edge. -/
private theorem select_plan_edges {p : Problem V} (hd : EdgeDominating p)
    (h0 : ∀ S, 0 ≤ p.card S) {t : JoinTree V} (hn : t.leaves.Nodup)
    (ht : NoCrossProducts p t) :
    ∃ E : Finset (Finset V), Assignment p E (Subtree · t) ∧ E.card + 1 ≤ t.leafSet.card ∧
      (∀ x ∈ t.leafSet, ∀ y ∈ t.leafSet, (selectedGraph p E).Reachable x y) ∧
      (∑ e ∈ E, p.card e) ≤ COut p t ∧
      (2 ≤ t.leafSet.card → ∃ a b, (selectedGraph p E).Adj a b ∧
        Assignment p (E.erase {a, b}) (ProperSubtree · t) ∧
        (∃ l r, t = .join l r ∧ l.leafSet ⊆ side (selectedGraph p E) a b ∧
          r.leafSet ⊆ side (selectedGraph p E) b a) ∧
        p.card t.leafSet + ∑ e ∈ E.erase {a, b}, p.card e ≤ COut p t) := by
  induction t with
  | leaf a =>
    refine ⟨∅, ⟨fun _ => .leaf a, by simp, by simp⟩, by simp, ?_, by simp, by simp⟩
    intro x hx y hy
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hx hy
    rw [hx, hy]
  | join l r ihl ihr =>
    have hc := connected_support hn ht
    have hdis := children_leafSets_disjoint l r hn
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
    obtain ⟨⟨a, ha, b, hb, hab⟩, hl, hr⟩ := ht
    obtain ⟨L, mapL, hL, reachL, costL, _⟩ := ihl hnl hl
    obtain ⟨R, mapR, hR, reachR, costR, _⟩ := ihr hnr hr
    let E := insert ({a, b} : Finset V) (L ∪ R)
    have hne : a ≠ b := fun he => disjoint_left.mp hdis ha (he.symm ▸ hb)
    have hbridge : (selectedGraph p E).Adj a b := ⟨⟨hne, hab⟩, mem_insert_self _ _⟩
    have hcost : p.card (JoinTree.join l r).leafSet + ∑ e ∈ E.erase {a, b}, p.card e ≤
        COut p (.join l r) := by
      rw [COut_join, ← JoinTree.leafSet_join, add_assoc]
      apply add_le_add_right
      refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_insert_subset _ _)
        (fun e _ _ => h0 e)) (le_trans ?_ (add_le_add costL costR))
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun e _ => h0 e)
    have hm := mapL.merge mapR hdis
    have hleft := left_reach mapL (show L ⊆ E from subset_union_left.trans (subset_insert _ _))
      (Finset.disjoint_right.mp hdis hb) reachL ha
    have hright := left_reach mapR (show R ⊆ E from subset_union_right.trans (subset_insert _ _))
      (Finset.disjoint_left.mp hdis ha) reachR hb
    refine ⟨E, hm.withRoot hdis ha hb hbridge.1, ?_, ?_, ?_, fun _ =>
      ⟨a, b, hbridge, hm.mono (erase_insert_subset _ _), ⟨l, r, rfl, hleft, hright⟩, hcost⟩⟩
    · rw [JoinTree.leafSet_join, card_union_of_disjoint hdis]
      have hE : E.card ≤ (L ∪ R).card + 1 := card_insert_le _ _
      have := card_union_le L R
      omega
    · have hreach : ∀ x ∈ (JoinTree.join l r).leafSet, (selectedGraph p E).Reachable x a := by
        rw [JoinTree.leafSet_join]
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact (reachL x hx a ha).mono <|
            selectedGraph_mono (subset_union_left.trans (subset_insert _ _))
        · refine Reachable.trans ?_ hbridge.reachable.symm
          exact (reachR x hx b hb).mono <|
            selectedGraph_mono (subset_union_right.trans (subset_insert _ _))
      exact fun x hx y hy => (hreach x hx).trans (hreach y hy).symm
    · have hdom : p.card {a, b} ≤ p.card (JoinTree.join l r).leafSet := by
        apply hd _ _ hc
        rw [JoinTree.leafSet_join]
        exact ⟨a, mem_union_left _ ha, b, mem_union_right _ hb, hne, hab, rfl⟩
      rw [← add_sum_erase E p.card hbridge.2]
      exact (add_le_add_left hdom _).trans hcost

theorem plan_witness {p : Problem V} {t : JoinTree V} (hd : EdgeDominating p)
    (h0 : ∀ S, 0 ≤ p.card S) (hn : 3 ≤ Fintype.card V) (ht : IsValidPlan p t) :
    ∃ (W : SimpleGraph V) (a b : V), W.IsTree ∧ W ≤ queryGraph p ∧ W.Adj a b ∧
      RootSplit W a b t ∧ ∀ M : Finset (Finset V),
        (∀ e ∈ M, ∃ x y, W.Adj x y ∧ e = {x, y} ∧ e ≠ {a, b}) →
        Assignment p M (ProperSubtree · t) ∧ p.card univ + ∑ e ∈ M, p.card e ≤ COut p t := by
  obtain ⟨E, _, hsize, hreach, _, hroot⟩ := select_plan_edges hd h0 ht.1.1 ht.2
  rw [ht.1.2, card_univ] at hsize hroot
  rw [ht.1.2] at hreach
  obtain ⟨a, b, hab, hm, hsplit, hcost⟩ := hroot (by omega)
  have hc : (selectedGraph p E).Connected :=
    { preconnected := fun x y => hreach x (mem_univ _) y (mem_univ _)
      nonempty := ⟨a⟩ }
  have hw := selectedGraph_tree hc hsize
  refine ⟨selectedGraph p E, a, b, hw, fun _ _ h => h.1, hab, ?_, ?_⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := hsplit
    have hd := (bridge_split hw hab).1
    have hf := ht.1.2
    rw [JoinTree.leafSet_join] at hf
    refine ⟨l, r, rfl, Subset.antisymm ?_ hl, Subset.antisymm ?_ hr⟩
    · intro x hx
      exact (mem_union.mp (hf.symm ▸ mem_univ x)).resolve_right fun h =>
        disjoint_left.mp hd hx (hr h)
    · intro x hx
      exact (mem_union.mp (hf.symm ▸ mem_univ x)).resolve_left fun h =>
        disjoint_left.mp hd (hl h) hx
  intro M hM
  have hsub : M ⊆ E.erase {a, b} := by
    intro e he
    obtain ⟨x, y, hxy, rfl, hne⟩ := hM e he
    exact mem_erase.mpr ⟨hne, hxy.2⟩
  refine ⟨hm.mono hsub, ?_⟩
  exact le_trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub
    (fun e _ _ => h0 e)) _) hcost

end PlanWitness

section Budget

variable (p : Problem V) [DecidableRel p.Adj]

instance queryDecidable : DecidableRel (queryGraph p).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (p.Adj x y ∨ p.Adj y x)))

/-- Unlike a filter over all subsets of V, this examines only ordered pairs. -/
def edges : Finset (Finset V) :=
  (univ.offDiag.filter (fun xy : V × V => p.Adj xy.1 xy.2 ∨ p.Adj xy.2 xy.1)).image
    fun xy => {xy.1, xy.2}

theorem edges_eq : edges p = queryEdges p := by
  ext e
  simp only [edges, mem_image, mem_filter, mem_offDiag, mem_univ, true_and, mem_queryEdges]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, hxy⟩, rfl⟩
    exact ⟨x, y, h, hxy, rfl⟩
  · rintro ⟨x, y, h, hxy, rfl⟩
    exact ⟨(x, y), ⟨h, hxy⟩, rfl⟩

def affordableAt (U : ℚ) (k : ℕ) : Finset (Finset (Finset V)) :=
  ((edges p).powersetCard k).filter fun M =>
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ p.card univ + ∑ e ∈ M, p.card e < U

variable {p} {U : ℚ} {M : Finset (Finset V)} {k : ℕ}

theorem mem_affordableAt : M ∈ affordableAt p U k ↔
    M.card = k ∧ MatchingOn (queryGraph p) univ M ∧ p.card univ + ∑ e ∈ M, p.card e < U := by
  rw [affordableAt, mem_filter, mem_powersetCard, edges_eq]
  constructor
  · rintro ⟨⟨h, rfl⟩, hd, hc⟩
    refine ⟨rfl, ⟨?_, fun _ he _ hf => hd _ he _ hf⟩, hc⟩
    intro e he
    obtain ⟨x, y, hxy, hx, rfl⟩ := mem_queryEdges.mp (h he)
    exact ⟨x, mem_univ _, y, mem_univ _, ⟨hxy, hx⟩, rfl⟩
  · rintro ⟨rfl, ⟨h, hd⟩, hc⟩
    refine ⟨⟨?_, rfl⟩, fun _ he _ hf => hd he hf, hc⟩
    intro e he
    obtain ⟨x, _, y, _, hx, rfl⟩ := h e he
    exact mem_queryEdges.mpr ⟨x, y, hx.1, hx.2, rfl⟩

/-- Stop at the first infeasible cardinality. Only layers through h_D + 1
are generated; no full powerset of edges is needed. -/
private def scan (p : Problem V) [DecidableRel p.Adj] (U : ℚ) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | n + 1 => if (affordableAt p U (j+1)).Nonempty then scan p U (j+1) n else j

def hD (p : Problem V) [DecidableRel p.Adj] (U : ℚ) : ℕ :=
  scan p U 0 (edges p).card

private theorem scan_max (h0 : ∀ S, 0 ≤ p.card S) (hm : M ∈ affordableAt p U k)
    (j n : ℕ) (h : k ≤ j+n) : k ≤ scan p U j n := by
  induction n generalizing j with
  | zero => simpa [scan] using h
  | succ n ih =>
    rw [scan]
    split
    · exact ih (j+1) (by omega)
    · rename_i hno
      by_contra! hlt
      obtain ⟨rfl, ⟨he, hd⟩, hc⟩ := mem_affordableAt.mp hm
      obtain ⟨N, hN, hcard⟩ := exists_subset_card_eq hlt
      exact hno ⟨N, mem_affordableAt.mpr ⟨hcard,
        ⟨fun e hn => he e (hN hn), fun _ hx _ hy => hd (hN hx) (hN hy)⟩,
        lt_of_le_of_lt (add_le_add_right (sum_le_sum_of_subset_of_nonneg hN
          (fun e _ _ => h0 e)) _) hc⟩⟩

theorem le_hD (h0 : ∀ S, 0 ≤ p.card S) (hm : M ∈ affordableAt p U k) : k ≤ hD p U := by
  apply scan_max h0 hm
  obtain ⟨hs, rfl⟩ := mem_powersetCard.mp (mem_filter.mp hm).1
  simpa using card_le_card hs

private theorem scan_attained (p : Problem V) [DecidableRel p.Adj] (U : ℚ) (j n : ℕ)
    (hj : j = 0 ∨ (affordableAt p U j).Nonempty) :
    scan p U j n = 0 ∨ (affordableAt p U (scan p U j n)).Nonempty := by
  induction n generalizing j with
  | zero => exact hj
  | succ n ih =>
    rw [scan]
    split
    · exact ih _ (Or.inr ‹_›)
    · exact hj

theorem hD_attained (p : Problem V) [DecidableRel p.Adj] (U : ℚ) :
    hD p U = 0 ∨ (affordableAt p U (hD p U)).Nonempty :=
  scan_attained p U 0 _ (.inl rfl)


/-- Agreement with the list-based matching budget of `QueryGraph`. -/
theorem affordableAt_iff (h0 : ∀ S, 0 ≤ p.card S) :
    (affordableAt p U k).Nonempty ↔
    ∃ L, AffordableMatching p univ U L ∧ L.length = k := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨rfl, ⟨he, hd⟩, hc⟩ := mem_affordableAt.mp hM
    refine ⟨M.toList, ⟨(nodup_toList _).pairwise_of_forall_ne (fun _ hx _ hy =>
      hd (mem_toList.mp hx) (mem_toList.mp hy)), ?_, ?_⟩, length_toList _⟩
    · intro e heL
      have hem := mem_toList.mp heL
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he e hem
      exact mem_activeEdges.mpr ⟨⟨x, hx, y, hy, hxy.1, hxy.2, rfl⟩, lt_of_le_of_lt
        (add_le_add_right (single_le_sum (fun e _ => h0 e) hem) _) hc⟩
    · rw [← List.sum_toFinset p.card (nodup_toList _), toList_toFinset]
      exact hc
  · rintro ⟨L, ⟨hd, he, hc⟩, rfl⟩
    have hn : L.Nodup := hd.imp_of_mem fun {e f} hem _ hef heq => by
      subst f
      obtain ⟨x, _, y, _, _, _, rfl⟩ := (mem_activeEdges.mp (he e hem)).1
      exact disjoint_left.mp hef (mem_insert_self _ _) (mem_insert_self _ _)
    refine ⟨L.toFinset, mem_affordableAt.mpr ⟨List.toFinset_card_of_nodup hn, ⟨?_, ?_⟩, ?_⟩⟩
    · intro e hem
      obtain ⟨x, hx, y, hy, hxy, ha, rfl⟩ :=
        (mem_activeEdges.mp (he e (List.mem_toFinset.mp hem))).1
      exact ⟨x, hx, y, hy, ⟨hxy, ha⟩, rfl⟩
    · have hp : L.Pairwise (fun e f => e ≠ f → Disjoint e f) := by
        apply hd.imp; exact fun h _ => h
      intro e he f hf
      exact List.Pairwise.forall_of_forall_of_flip (fun _ _ h => (h rfl).elim) hp
        (hd.imp fun h _ => h.symm) (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf)
    · rwa [List.sum_toFinset p.card hn]

/-- Exactly the maximum affordable matching cardinality, with default zero
if even the empty matching exceeds the budget. -/
theorem hD_maximum (p : Problem V) [DecidableRel p.Adj] (h0 : ∀ S, 0 ≤ p.card S) (U : ℚ) :
    (hD p U = 0 ∨ ∃ L, AffordableMatching p univ U L ∧ L.length = hD p U) ∧
      ∀ L, AffordableMatching p univ U L → L.length ≤ hD p U := by
  refine ⟨(hD_attained p U).imp_right (affordableAt_iff h0).mp, ?_⟩
  intro L hL
  obtain ⟨M, hM⟩ := (affordableAt_iff h0).mpr ⟨L, hL, rfl⟩
  exact le_hD h0 hM

end Budget

def cyclomatic (p : Problem V) [DecidableRel p.Adj] : ℕ :=
  (queryGraph p).edgeFinset.card + 1 - Fintype.card V

theorem cyclomatic_eq {p : Problem V} [DecidableRel p.Adj] (hc : (queryGraph p).Connected) :
    (queryGraph p).edgeFinset.card + 1 = Fintype.card V + cyclomatic p := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  exact (Nat.add_sub_of_le h).symm

section Strict

variable {p : Problem V} [DecidableRel p.Adj] {U : ℚ} {W : SimpleGraph V} {a b : V}

omit [Fintype V] in
private theorem matching_sub {A : Finset V} {M : Finset (Finset V)} (hm : MatchingOn W A M)
    {e : Finset V} (he : e ∈ M) : e ⊆ A := by
  obtain ⟨x, hx, y, hy, _, rfl⟩ := hm.1 e he
  exact insert_subset hx (singleton_subset_iff.mpr hy)

omit [DecidableRel p.Adj] in
private theorem matching_union {A B : Finset V} (hd : Disjoint A B)
    {M N : Finset (Finset V)} (hm : MatchingOn W A M) (hn : MatchingOn W B N)
    (hle : W ≤ queryGraph p) :
    Disjoint M N ∧ MatchingOn (queryGraph p) univ (M ∪ N) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x, hx, y, _, _, rfl⟩ := hm.1 e he
    exact disjoint_left.mp hd hx (matching_sub hn hf (mem_insert_self _ _))
  · intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨x, _, y, _, hxy, rfl⟩ := hm.1 e h
      exact ⟨x, mem_univ _, y, mem_univ _, hle hxy, rfl⟩
    · obtain ⟨x, _, y, _, hxy, rfl⟩ := hn.1 e h
      exact ⟨x, mem_univ _, y, mem_univ _, hle hxy, rfl⟩
  · rw [coe_union]
    exact hm.2.union hn.2 (fun _ he _ hf _ => Disjoint.mono
      (matching_sub hm he) (matching_sub hn hf) hd)

/-- The budget charges every pair of side matchings, not only the two maxima. -/
theorem side_affordable (hw : W.IsTree) (hle : W ≤ queryGraph p) (hab : W.Adj a b)
    (hc : ∀ M : Finset (Finset V), (∀ e ∈ M, ∃ x y, W.Adj x y ∧ e = {x,y} ∧ e ≠ {a,b}) →
      p.card univ + ∑ e ∈ M, p.card e < U)
    {M N : Finset (Finset V)} (hm : MatchingOn W (side W a b) M)
    (hn : MatchingOn W (side W b a) N) : M ∪ N ∈ affordableAt p U (M.card + N.card) := by
  have hd := (bridge_split hw hab).1
  obtain ⟨hdis, hmatch⟩ := matching_union hd hm hn hle
  refine mem_affordableAt.mpr ⟨card_union_of_disjoint hdis, hmatch, hc _ ?_⟩
  intro e he
  rcases mem_union.mp he with h | h
  · obtain ⟨x, _, y, _, hxy, rfl⟩ := hm.1 e h
    refine ⟨x, y, hxy, rfl, fun heq => ?_⟩
    exact disjoint_left.mp hd (matching_sub hm h (show b ∈ _ by rw [heq]; simp))
      (mem_side.mpr .rfl)
  · obtain ⟨x, _, y, _, hxy, rfl⟩ := hn.1 e h
    refine ⟨x, y, hxy, rfl, fun heq => ?_⟩
    exact disjoint_left.mp hd (mem_side.mpr .rfl)
      (matching_sub hn h (show a ∈ _ by rw [heq]; simp))

omit [Fintype V] in
private theorem embed_matching {S : Finset V}
    {M : Finset (Finset (↑S : Set V))} (h : MatchingOn (W.induce (↑S : Set V)) univ M) :
    ∃ N, MatchingOn W S N ∧ N.card = M.card := by
  let f : (↑S : Set V) ↪ V := Function.Embedding.subtype _
  refine ⟨M.image (Finset.map f), ⟨?_, ?_⟩, card_image_of_injective _ (map_injective f)⟩
  · intro e he
    obtain ⟨e, heM, rfl⟩ := mem_image.mp he
    obtain ⟨x, _, y, _, hxy, rfl⟩ := h.1 e heM
    exact ⟨x, x.property, y, y.property, hxy, by rw [map_insert, map_singleton]; rfl⟩
  · intro e he g hg hne
    obtain ⟨e, heM, rfl⟩ := mem_image.mp he
    obtain ⟨g, hgM, rfl⟩ := mem_image.mp hg
    exact (disjoint_map f).mpr (h.2 heM hgM (fun heq => hne (congrArg _ heq)))

/-- The matching number of one component, as an induced tree. -/
noncomputable def sideNu (W : SimpleGraph V) (a b : V) : ℕ :=
  matchingNumber (W.induce (↑(side W a b) : Set V))

private theorem side_bound [DecidableRel W.Adj] (hw : W.IsTree) (a b : V) :
    SideBound W (side W a b) (sideNu W a b) := by
  apply sideBound_of_cover hw
  obtain ⟨A, hA, he⟩ := exists_min_vertex_cover (W.induce (↑(side W a b) : Set V))
  rw [minVertexCoverSize_eq_matchingNumber (side_tree hw a b).isAcyclic] at he
  exact ⟨A, hA, he.le⟩

theorem strict_improver_witness (hd : EdgeDominating p) (h0 : ∀ S, 0 ≤ p.card S)
    (hn : 3 ≤ Fintype.card V) {t : JoinTree V} (ht : IsValidPlan p t) (hu : COut p t < U) :
    ∃ (W : SimpleGraph V) (a b : V), W.IsTree ∧ W ≤ queryGraph p ∧ W.Adj a b ∧
      RootSplit W a b t ∧ sideNu W a b + sideNu W b a ≤ hD p U := by
  obtain ⟨W, a, b, hw, hle, hab, hsplit, hcost⟩ := plan_witness hd h0 hn ht
  obtain ⟨M, hm, em⟩ := exists_max_matching (W.induce (↑(side W a b) : Set V))
  obtain ⟨N, hn, en⟩ := exists_max_matching (W.induce (↑(side W b a) : Set V))
  obtain ⟨M', hm', em'⟩ := embed_matching hm
  obtain ⟨N', hn', en'⟩ := embed_matching hn
  refine ⟨W, a, b, hw, hle, hab, hsplit, ?_⟩
  unfold sideNu
  rw [← em, ← en, ← em', ← en']
  exact le_hD h0 (side_affordable hw hle hab (fun X h => (hcost X h).2.trans_lt hu) hm' hn')

theorem strict_improver_nonLeaves_bound (hd : EdgeDominating p) (h0 : ∀ S, 0 ≤ p.card S)
    (hn : 3 ≤ Fintype.card V) {t : JoinTree V} (ht : IsValidPlan p t) (hu : COut p t < U) :
    (nonLeaves (queryGraph p)).card ≤ 2 * hD p U + 2 * cyclomatic p := by
  classical
  obtain ⟨W, a, b, hw, hle, hab, _, hbudget⟩ := strict_improver_witness hd h0 hn ht hu
  exact cyclomatic_nonLeaves hw hle hab (side_bound hw a b) (side_bound hw b a)
    hbudget (cyclomatic_eq (hw.connected.mono hle))

end Strict

section Connectivity

omit [DecidableEq V] in
/-- A nonempty edge-closed set in a connected graph contains every vertex. -/
private theorem closed_univ {G : SimpleGraph V} (hc : G.Connected) {S : Finset V}
    (hs : S.Nonempty) (step : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∈ S) : S = univ := by
  obtain ⟨x, hx⟩ := hs
  apply eq_univ_of_forall
  intro y
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (step h hx)

theorem exists_valid {p : Problem V} (hc : (queryGraph p).Connected) :
    ∃ t, IsValidPlan p t := by
  classical
  let family := univ.filter (fun S : Finset V => ∃ t, On p S t)
  have leaf (x : V) : On p {x} (.leaf x) := ⟨by simp, by simp, trivial⟩
  obtain ⟨x⟩ := hc.nonempty
  have hne : family.Nonempty := ⟨{x}, mem_filter.mpr ⟨mem_univ _, _, leaf x⟩⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image family Finset.card hne
  obtain ⟨t, ht⟩ := (mem_filter.mp hA).2
  have heq : A = univ := by
    apply closed_univ hc (ht.1 ▸ leafSet_nonempty t)
    intro a b hab ha
    by_contra hb
    have hsplit : Legal p (A ∪ {b}) A {b} :=
      ⟨rfl, disjoint_singleton_right.mpr hb, ⟨a, ha, b, mem_singleton_self _, hab.2⟩,
        ⟨_, ht⟩, ⟨_, leaf b⟩⟩
    have hm := hmax (A ∪ {b}) (mem_filter.mpr ⟨mem_univ _, _, glue hsplit ht (leaf b)⟩)
    rw [card_union_of_disjoint hsplit.2.1, card_singleton] at hm
    omega
  exact ⟨t, on_univ_iff_valid.mp (heq ▸ ht)⟩

/-- Remove diagonal data: `Problem.Adj` itself need not be loopless, but a
crossing edge of a duplicate-free plan always has distinct endpoints. -/
def simple (p : Problem V) : Problem V := ⟨(queryGraph p).Adj, p.card⟩

variable {p : Problem V}

instance simpleDecidable [DecidableRel p.Adj] : DecidableRel (simple p).Adj := queryDecidable p

private theorem simple_adj {x y : V} : CrossAdj (simple p) x y ↔ (queryGraph p).Adj x y :=
  ⟨fun h => h.elim id (fun e => (show (queryGraph p).Adj y x from e).symm), Or.inl⟩

private theorem simple_valid (t : JoinTree V) : IsValidPlan (simple p) t ↔ IsValidPlan p t := by
  suffices h : t.leaves.Nodup → (NoCrossProducts (simple p) t ↔ NoCrossProducts p t) from
    and_congr_right (fun hf => h hf.1)
  induction t with
  | leaf => exact fun _ => Iff.rfl
  | join l r ihl ihr =>
    intro hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    simp only [NoCrossProducts, ihl hl, ihr hr]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, hx, y, hy, (simple_adj.mp hxy).2⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      have hne : x ≠ y := fun he => disjoint_left.mp (children_leafSets_disjoint l r hn)
        hx (he.symm ▸ hy)
      exact ⟨x, hx, y, hy, simple_adj.mpr ⟨hne, hxy⟩⟩

private theorem simple_cost (t : JoinTree V) : COut (simple p) t = COut p t := by
  induction t with
  | leaf => rfl
  | join l r hl hr => rw [COut_join, COut_join, hl, hr]; rfl

private theorem simple_optimum {z : ℚ} : IsOptimumValue (simple p) z ↔ IsOptimumValue p z := by
  simp only [IsOptimumValue, simple_valid, simple_cost]

private theorem simple_edges (e : Finset V) : e ∈ queryEdges p ↔ EdgeWithin (simple p) univ e := by
  rw [mem_queryEdges]
  constructor
  · rintro ⟨x, y, hn, hxy, rfl⟩
    exact ⟨x, mem_univ _, y, mem_univ _, hn, simple_adj.mpr ⟨hn, hxy⟩, rfl⟩
  · rintro ⟨x, _, y, _, hn, hxy, rfl⟩
    exact ⟨x, y, hn, (simple_adj.mp hxy).2, rfl⟩

end Connectivity

section LayoutConstruction

variable {p : Problem V} [DecidableRel p.Adj]

private theorem unique_neighbor (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)
    {v : V} (hv : v ∉ nonLeaves (queryGraph p)) :
    ∃! w, w ∈ (queryGraph p).neighborFinset v ∧ True := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
  have hcard : ((queryGraph p).neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    rw [mem_nonLeaves] at hv
    omega
  have hm := ((queryGraph p).mem_neighborFinset v w).mpr hw
  exact ⟨w, ⟨hm, trivial⟩, fun _ hu => card_le_one_iff.mp hcard hu.1 hm⟩

private def anchor (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V) (v : V) : V :=
  if h : v ∈ nonLeaves (queryGraph p) then v
  else Finset.choose (fun _ => True) _ (unique_neighbor hc hn h)

variable (hc : (queryGraph p).Connected) (hn : 3 ≤ Fintype.card V)

private theorem pendant_iff {v : V} (hv : v ∉ nonLeaves (queryGraph p)) (w : V) :
    (queryGraph p).Adj v w ↔ w = anchor hc hn v := by
  rw [anchor, dite_eq_right hv, ← mem_neighborFinset]
  have hu := unique_neighbor hc hn hv
  have hm := Finset.choose_spec (fun _ => True) _ hu
  exact ⟨fun h => hu.unique ⟨h, trivial⟩ hm, fun h => h.symm ▸ hm.1⟩

private theorem anchor_mem (v : V) : anchor hc hn v ∈ nonLeaves (queryGraph p) := by
  by_cases hv : v ∈ nonLeaves (queryGraph p)
  · simp [anchor, hv]
  by_contra hu
  let u := anchor hc hn v
  have hvu : (queryGraph p).Adj v u := (pendant_iff hc hn hv u).mpr rfl
  have heq : v = anchor hc hn u := (pendant_iff hc hn hu v).mp hvu.symm
  have hs : ({v, u} : Finset V) = univ := by
    apply closed_univ hc (by simp)
    intro x y hxy hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_of_mem (mem_singleton.mpr ((pendant_iff hc hn hv y).mp hxy))
    · rw [mem_singleton] at hx
      rw [hx] at hxy
      exact mem_insert.mpr (.inl (((pendant_iff hc hn hu y).mp hxy).trans heq.symm))
  have := congrArg Finset.card hs
  rw [card_pair hvu.ne, card_univ] at this
  omega

def leafLayout : Layout (simple p) ↥(nonLeaves (queryGraph p)) where
  H := univ \ nonLeaves (queryGraph p)
  anchor := anchor hc hn
  color := fun v => ⟨anchor hc hn v, anchor_mem hc hn v⟩
  anchor_core := fun v _ h => (mem_sdiff.mp h).2 (anchor_mem hc hn v)
  pendant := fun _ hv w => simple_adj.trans (pendant_iff hc hn (mem_sdiff.mp hv).2 w)

theorem layout_core : core (leafLayout hc hn) univ = nonLeaves (queryGraph p) := by
  simp [core, leafLayout]

theorem core_nonempty : (core (leafLayout hc hn) univ).Nonempty := by
  obtain ⟨v⟩ := hc.nonempty
  rw [layout_core]
  exact ⟨_, anchor_mem hc hn v⟩

end LayoutConstruction

section Small

variable {p : Problem V}

private theorem small_cost (hn : Fintype.card V ≤ 2) {t : JoinTree V} (ht : IsValidPlan p t) :
    COut p t = rootCharge p univ := by
  cases t with
  | leaf v =>
    rw [← ht.1.2, JoinTree.leafSet_leaf, rootCharge_singleton, COut_leaf]
  | join l r =>
    obtain ⟨hl, hr, hleg⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    obtain ⟨h, hx, hy⟩ := legalCard hleg
    rw [card_univ] at h
    obtain ⟨x, rfl⟩ := (leafSet_card_eq_one_iff_leaf hl.2.1).mp (by omega)
    obtain ⟨y, rfl⟩ := (leafSet_card_eq_one_iff_leaf hr.2.1).mp (by omega)
    rw [COut_join, hleg.1, rootCharge, card_univ, ite_eq_right (by omega), COut_leaf, COut_leaf,
      add_zero, add_zero]

private theorem small_optimum (hc : (queryGraph p).Connected) (hn : Fintype.card V ≤ 2) :
    IsOptimumValue p (rootCharge p univ) := by
  obtain ⟨t, ht⟩ := exists_valid hc
  exact ⟨⟨t, ht, small_cost hn ht⟩, fun _ hu => (small_cost hn hu).symm.le⟩

end Small

section Factorization

variable {p : Problem V} [DecidableRel p.Adj] {C : Type*} [DecidableEq C] [Fintype C]

omit [DecidableRel p.Adj] in
theorem factors_nonnegative (d : Factors p) (S : Finset V) : 0 ≤ p.card S := by
  rw [d.card_eq]
  exact d.floor_nn.trans (le_max_left _ _)

private def coreProduct (d : Factors p) (A : Finset V) : ℚ :=
  (∏ v ∈ A, d.base v) * ∏ e ∈ edgesIn (edges p) A, d.sel e

private def pendantProduct (d : Factors p) (l : Layout (simple p) C) (v : V) : ℚ :=
  d.base v * d.sel (anchorEdge l v)

omit [DecidableEq C] [Fintype C] in
private theorem factorization (d : Factors p) (l : Layout (simple p) C) :
    HasProductCard l (coreProduct d) (pendantProduct d l) d.floor ∧
      (∀ A, 0 ≤ coreProduct d A) ∧ (∀ v ∈ l.H, 0 ≤ pendantProduct d l v) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coreProduct pendantProduct
    rw [edges_eq]
    exact hasProductCard_of_induced l simple_edges d.base d.sel d.floor d.card_eq
  · intro A
    rw [coreProduct, edges_eq]
    exact mul_nonneg (prod_nonneg fun v _ => d.base_nn v)
      (prod_nonneg fun e he => d.sel_nn _ (mem_filter.mp he).1)
  · intro v hv
    apply mul_nonneg (d.base_nn v)
    apply d.sel_nn
    have hne : v ≠ l.anchor v := fun h => l.anchor_core v hv (h ▸ hv)
    exact (simple_edges _).mpr ⟨v, mem_univ _, _, mem_univ _, hne,
      (l.pendant v hv _).mpr rfl, rfl⟩

def quotientCharge (d : Factors p) (l : Layout (simple p) C) : RootCharge V C :=
  relaxedCharge l (coreProduct d) (pendantProduct d l) d.floor

private theorem full_derivation (d : Factors p) (hc : (queryGraph p).Connected)
    (l : Layout (simple p) C) (hne : (core l univ).Nonempty) :
    ∃ s z, Derives l (quotientCharge d l) (core l univ) (inventory l univ) s z := by
  obtain ⟨t, ht⟩ := exists_valid hc
  obtain ⟨hprod, hP, hq⟩ := factorization d l
  obtain ⟨z, hz, _⟩ := relaxed_full_admissible hne hprod hP hq ((simple_valid t).mpr ht)
  exact ⟨_, z, hz⟩

private theorem quotient_optimum (d : Factors p) (hc : (queryGraph p).Connected)
    (hn : 3 ≤ Fintype.card V) (z : ℚ) :
    let l := leafLayout hc hn
    let D := Derives l (quotientCharge d l) (core l univ) (inventory l univ)
    ((∃ s, D s z) ∧ ∀ s w, D s w → z ≤ w) ↔ IsOptimumValue p z := by
  let l := leafLayout hc hn
  obtain ⟨hprod, hP, hq⟩ := factorization d l
  have hpa : ∀ u ∈ l.H, ∀ v ∈ l.H, l.color u = l.color v → l.anchor u = l.anchor v :=
    fun _ _ _ _ h => congrArg Subtype.val h
  exact (per_anchor_optimum_iff hpa hprod hP hq z).trans simple_optimum

end Factorization

section Chart

variable {C : Type*} [Fintype C] [DecidableEq C] {p : Problem V}

/-- The table stores one minimum per footprint, without a profile coordinate. -/
abbrev ChartKey (V C : Type*) := Finset V × (C → ℕ)

def chartStates (d : Layout p C) : Finset (ChartKey V C) :=
  (core d univ).powerset ×ˢ
    Fintype.piFinset (fun c => range (inventory d univ c + 1))

theorem chartStates_card (d : Layout p C) :
    (chartStates d).card = 2 ^ (core d univ).card * ∏ c, (inventory d univ c + 1) := by
  simp only [chartStates, card_product, card_powerset, Fintype.card_piFinset, card_range]

theorem chartStates_card_le (d : Layout p C) (hne : (core d univ).Nonempty)
    (hk : (core d univ).card = Fintype.card C) :
    (chartStates d).card ≤ (2 * Fintype.card V) ^ Fintype.card C := by
  rw [chartStates_card, hk, mul_pow]
  apply Nat.mul_le_mul_left
  obtain ⟨v, hv⟩ := hne
  have h : ∀ c, inventory d univ c + 1 ≤ Fintype.card V := by
    intro c
    apply card_lt_univ_of_notMem (x := v)
    exact fun he => (mem_sdiff.mp hv).2 ((mem_colorClass d).mp he).1.2
  simpa using Finset.prod_le_prod (s := (univ : Finset C)) (fun c _ => h c)

private theorem chart_mem {d : Layout p C} {charge : RootCharge V C} {A h s z}
    (hd : Derives d charge A h s z) : (A, h) ∈ chartStates d := by
  obtain ⟨_, hdis, hcap⟩ := hd.feasible
  refine mem_product.mpr ⟨mem_powerset.mpr (fun _ hx =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdis hx⟩), Fintype.mem_piFinset.mpr ?_⟩
  intro c
  apply mem_range.mpr
  refine Nat.lt_succ_of_le ((hcap c).trans (card_le_card ?_))
  intro v hv
  obtain ⟨⟨hvH, hvc⟩, _⟩ := (mem_eligible d).mp hv
  exact (mem_colorClass d).mpr ⟨⟨mem_univ v, hvH⟩, hvc⟩

def chartRank (x : ChartKey V C) : ℕ := x.1.card + ∑ c, x.2 c

omit [Fintype V] [DecidableEq V] in
private theorem chartRank_append (A : Finset V) (h : C → ℕ) (c : C) :
    chartRank (A, h) < chartRank (A, bump h c) := by
  simp only [chartRank, bump, sum_add_distrib]
  simp

private def chartPlus (x y : ChartKey V C) : ChartKey V C :=
  (x.1 ∪ y.1, fun c => x.2 c + y.2 c)

omit [Fintype V] [DecidableEq C] in
private theorem chartRank_split (x y : ChartKey V C) (hdis : Disjoint x.1 y.1) :
    chartRank (chartPlus x y) = chartRank x + chartRank y := by
  simp only [chartRank, chartPlus, card_union_of_disjoint hdis, sum_add_distrib]
  omega

private def chartRight (x l : ChartKey V C) : ChartKey V C :=
  (x.1 \ l.1, fun c => x.2 c - l.2 c)

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem chartRight_plus (l r : ChartKey V C) (hdis : Disjoint l.1 r.1) :
    chartRight (chartPlus l r) l = r := by
  simp [chartRight, chartPlus, union_sdiff_cancel_left hdis]

def chartLayer (d : Layout p C) (n : ℕ) : Finset (ChartKey V C) :=
  (chartStates d).filter fun x => chartRank x = n

theorem chartLayer_card_le (d : Layout p C) (n : ℕ) :
    ∑ i ∈ range n, (chartLayer d i).card ≤ (chartStates d).card := by
  unfold chartLayer
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

/-- Even counting rejected split tests, each output/left-child pair is tested at most once. -/
theorem chart_binary_le (d : Layout p C) (n : ℕ) :
    ∑ i ∈ range n, ∑ _x ∈ chartLayer d i, (chartStates d).card ≤ (chartStates d).card ^ 2 := by
  simp only [sum_const, smul_eq_mul, ← sum_mul, sq]
  exact Nat.mul_le_mul_right _ (chartLayer_card_le d n)

variable [DecidableRel p.Adj]

local instance chartDecCross (A B : Finset V) : Decidable (HasCrossingEdge p A B) := by
  unfold HasCrossingEdge CrossAdj
  infer_instance

/-- For each output and left child, disjointness and inventory addition force the sibling. -/
def chartSplits (d : Layout p C) (x : ChartKey V C) : Finset (ChartKey V C) :=
  (chartStates d).filter fun l =>
    chartPlus l (chartRight x l) = x ∧ HasCrossingEdge p l.1 (chartRight x l).1

theorem chartSplits_card_le (d : Layout p C) :
    ∑ x ∈ chartStates d, (chartSplits d x).card ≤ (chartStates d).card ^ 2 := by
  rw [sq, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => card_filter_le _ _

abbrev Chart (V C : Type*) := Finset (ChartKey V C × Rat)

private def chartLookup (t : Chart V C) (x : ChartKey V C) : Finset Rat :=
  (t.filter fun e => e.1 = x).image Prod.snd

omit [Fintype V] [DecidableEq C] in
private theorem mem_chartLookup {t : Chart V C} {x : ChartKey V C} {z : Rat} :
    z ∈ chartLookup t x ↔ (x, z) ∈ t := by
  simp [chartLookup]

private def chartPred (h : C → ℕ) (c : C) : C → ℕ :=
  fun j => h j - if c = j then 1 else 0

omit [Fintype C] in
private theorem chartPred_bump (h : C → ℕ) (c : C) : chartPred (bump h c) c = h := by
  funext j
  simp [chartPred, bump]

private def chartAppends (d : Layout p C) (x : ChartKey V C) : Finset C :=
  univ.filter fun c => bump (chartPred x.2 c) c = x.2 ∧ chartPred x.2 c c < capacity d x.1 c

private def chartCosts (d : Layout p C) (charge : RootCharge V C)
    (t : Chart V C) (x : ChartKey V C) : Finset Rat :=
  (if ∃ v ∈ core d univ, x = ({v}, fun _ => 0) then {0} else ∅) ∪
    ((chartAppends d x).biUnion fun c =>
      (chartLookup t (x.1, chartPred x.2 c)).image fun z => charge x.1 x.2 + z) ∪
    ((chartSplits d x).biUnion fun l =>
      (chartLookup t l ×ˢ chartLookup t (chartRight x l)).image fun zw =>
        charge x.1 x.2 + zw.1 + zw.2)

private def chartMin (s : Finset Rat) : Option Rat :=
  if h : s.Nonempty then some (s.min' h) else none

/-- Materialize just the new layer. Both binary children and the predecessor of an
    append have strictly smaller rank, so no old transition needs to be relaxed again. -/
def chartTable (d : Layout p C) (charge : RootCharge V C) : ℕ → Chart V C
  | 0 => ∅
  | n + 1 =>
    let t := chartTable d charge n
    t ∪ (chartLayer d n).biUnion fun x =>
      (chartMin (chartCosts d charge t x)).toFinset.image fun z => (x, z)

/-- Minimum over all derivations at the full footprint; `none` means unreachable. -/
def chartOpt (d : Layout p C) (charge : RootCharge V C) : Option Rat :=
  let x := (core d univ, inventory d univ)
  chartMin (chartLookup (chartTable d charge (chartRank x + 1)) x)

private theorem chartMin_mem {s : Finset Rat} {z : Rat} (h : chartMin s = some z) : z ∈ s := by
  unfold chartMin at h
  split at h
  · exact Option.some.inj h ▸ min'_mem _ _
  · contradiction

private theorem chartMin_le {s : Finset Rat} {z : Rat} (h : z ∈ s) :
    ∃ w, chartMin s = some w ∧ w ≤ z := by
  refine ⟨_, ?_, min'_le _ z h⟩
  simp [chartMin, show s.Nonempty from ⟨z, h⟩]

variable {d : Layout p C} {charge : RootCharge V C} {t : Chart V C} {x : ChartKey V C}
  {z : Rat} {n : ℕ}

private def ChartSound (d : Layout p C) (charge : RootCharge V C) (t : Chart V C) : Prop :=
  ∀ x z, (x, z) ∈ t → ∃ s, Derives d charge x.1 x.2 s z

private def ChartComplete (d : Layout p C) (charge : RootCharge V C) (t : Chart V C)
    (n : ℕ) : Prop :=
  ∀ A h s z, Derives d charge A h s z → chartRank (A, h) < n →
    ∃ w, ((A, h), w) ∈ t ∧ w ≤ z

private theorem chartCosts_sound (ht : ChartSound d charge t) (hz : z ∈ chartCosts d charge t x) :
    ∃ s, Derives d charge x.1 x.2 s z := by
  simp only [chartCosts, mem_union] at hz
  rcases hz with (h | h) | h
  · split at h
    next hbase =>
      obtain ⟨v, hv, rfl⟩ := hbase
      obtain rfl := mem_singleton.mp h
      exact ⟨_, .singleton (mem_sdiff.mp hv).2⟩
    next => exact (notMem_empty _ h).elim
  · obtain ⟨c, hc, ha'⟩ := mem_biUnion.mp h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha'
    obtain ⟨_, hb, hcap⟩ := mem_filter.mp hc
    obtain ⟨s, hs⟩ := ht _ _ (mem_chartLookup.mp hw)
    have ha := Derives.append hs hcap
    rw [hb] at ha
    exact ⟨_, ha⟩
  · obtain ⟨l, hl, h⟩ := mem_biUnion.mp h
    obtain ⟨⟨w, u⟩, hwu, rfl⟩ := mem_image.mp h
    obtain ⟨_, heq, hedge⟩ := mem_filter.mp hl
    obtain ⟨hw, hu⟩ := mem_product.mp hwu
    obtain ⟨_, h1⟩ := ht _ _ (mem_chartLookup.mp hw)
    obtain ⟨_, h2⟩ := ht _ _ (mem_chartLookup.mp hu)
    have hs := Derives.split h1 h2 disjoint_sdiff hedge
    change Derives _ _ (chartPlus l (chartRight x l)).1 (chartPlus l (chartRight x l)).2 _
      (charge (chartPlus l (chartRight x l)).1 (chartPlus l (chartRight x l)).2 + w + u) at hs
    rw [heq] at hs
    exact ⟨_, hs⟩

private theorem chartCosts_complete (ht : ChartComplete d charge t n) {A h s}
    (hd : Derives d charge A h s z) (hr : chartRank (A, h) = n) :
    ∃ w ∈ chartCosts d charge t (A, h), w ≤ z := by
  cases hd with
  | @singleton v hv =>
    have hv' : v ∈ core d univ := mem_sdiff.mpr ⟨mem_univ _, hv⟩
    refine ⟨0, mem_union.mpr (.inl (mem_union.mpr (.inl ?_))), le_rfl⟩
    rw [ite_eq_left ⟨v, hv', rfl⟩]
    exact mem_singleton_self _
  | @append A h s z c hd hc =>
    obtain ⟨w, hw, hle⟩ := ht _ _ _ _ hd ((chartRank_append _ _ _).trans_eq hr)
    refine ⟨_, mem_union.mpr (.inl (mem_union.mpr (.inr ?_))), add_le_add_right hle _⟩
    refine mem_biUnion.mpr ⟨c, ?_, mem_image.mpr ⟨w, ?_, rfl⟩⟩
    · simp [chartAppends, chartPred_bump, hc]
    · simpa only [chartPred_bump, mem_chartLookup] using hw
  | @split A B h k s s' z w hl hr' hdis he =>
    let l : ChartKey V C := (A, h)
    let r : ChartKey V C := (B, k)
    have hsum : chartRank l + chartRank r = n := (chartRank_split l r hdis).symm.trans hr
    have lp : 0 < chartRank l := Nat.add_pos_left (card_pos.mpr hl.feasible.1) _
    have rp : 0 < chartRank r := Nat.add_pos_left (card_pos.mpr hr'.feasible.1) _
    obtain ⟨u, hu, huz⟩ := ht _ _ _ _ hl (show chartRank l < n by omega)
    obtain ⟨v, hv, hvw⟩ := ht _ _ _ _ hr' (show chartRank r < n by omega)
    have hright := chartRight_plus l r hdis
    refine ⟨_, mem_union.mpr (.inr ?_), add_le_add (add_le_add_right huz _) hvw⟩
    refine mem_biUnion.mpr ⟨l, ?_, mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩
    · change l ∈ chartSplits d (chartPlus l r)
      refine mem_filter.mpr ⟨chart_mem hl, ?_⟩
      rw [hright]
      exact ⟨rfl, he⟩
    · refine mem_product.mpr ⟨mem_chartLookup.mpr hu, ?_⟩
      change v ∈ chartLookup t (chartRight (chartPlus l r) l)
      rw [hright, mem_chartLookup]
      exact hv

private theorem mem_chartTable_succ :
    (x, z) ∈ chartTable d charge (n + 1) ↔ (x, z) ∈ chartTable d charge n ∨
      x ∈ chartStates d ∧ chartRank x = n ∧
        chartMin (chartCosts d charge (chartTable d charge n) x) = some z := by
  rcases x with ⟨A, h⟩
  simp [chartTable, chartLayer, and_assoc]

private theorem chartTable_entry (h : (x, z) ∈ chartTable d charge n) :
    x ∈ chartStates d ∧
      chartMin (chartCosts d charge (chartTable d charge (chartRank x)) x) = some z := by
  induction n with
  | zero => simp [chartTable] at h
  | succ n ih =>
    rcases mem_chartTable_succ.mp h with hold | ⟨hx, hr, hm⟩
    · exact ih hold
    · exact ⟨hx, hr.symm ▸ hm⟩

/-- The materialized table has at most one entry per key. -/
theorem chartTable_card_le (d : Layout p C) (charge : RootCharge V C) (n : ℕ) :
    (chartTable d charge n).card ≤ (chartStates d).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x, z⟩ h
    exact (chartTable_entry h).1
  · rintro ⟨x, z⟩ hz ⟨y, w⟩ hw (hxy : x = y)
    subst y
    exact Prod.ext rfl
      (Option.some.inj ((chartTable_entry hz).2.symm.trans (chartTable_entry hw).2))

private theorem chartTable_spec (d : Layout p C) (charge : RootCharge V C) (n : ℕ) :
    ChartSound d charge (chartTable d charge n) ∧
      ChartComplete d charge (chartTable d charge n) n := by
  induction n with
  | zero =>
    constructor
    · intro x z hz
      simp [chartTable] at hz
    · intro A h s z hd hr
      exact (Nat.not_lt_zero _ hr).elim
  | succ n ih =>
    constructor
    · intro x z hz
      rcases mem_chartTable_succ.mp hz with hold | ⟨_, _, hmin⟩
      · exact ih.1 _ _ hold
      · exact chartCosts_sound ih.1 (chartMin_mem hmin)
    · intro A h s z hd hr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | heq
      · obtain ⟨w, hw, hle⟩ := ih.2 _ _ _ _ hd hlt
        exact ⟨w, mem_chartTable_succ.mpr (.inl hw), hle⟩
      · obtain ⟨u, hu, huz⟩ := chartCosts_complete ih.2 hd heq
        obtain ⟨w, hw, hwu⟩ := chartMin_le hu
        exact ⟨w, mem_chartTable_succ.mpr (.inr ⟨chart_mem hd, heq, hw⟩), hwu.trans huz⟩

theorem chartOpt_exact (d : Layout p C) (charge : RootCharge V C)
    (hex : ∃ s z, Derives d charge (core d univ) (inventory d univ) s z) :
    ∃ s z, chartOpt d charge = some z ∧ Derives d charge (core d univ) (inventory d univ) s z ∧
      ∀ t w, Derives d charge (core d univ) (inventory d univ) t w → z ≤ w := by
  obtain ⟨s, z, hd⟩ := hex
  let x := (core d univ, inventory d univ)
  obtain ⟨hsound, hcomplete⟩ := chartTable_spec d charge (chartRank x + 1)
  obtain ⟨w, hw, _⟩ := hcomplete _ _ _ _ hd (Nat.lt_succ_self _)
  obtain ⟨u, hu, _⟩ := chartMin_le (mem_chartLookup.mpr hw)
  obtain ⟨t, ht⟩ := hsound _ _ (mem_chartLookup.mp (chartMin_mem hu))
  refine ⟨t, u, hu, ht, ?_⟩
  intro s' z' hd'
  obtain ⟨w', hw', hwz⟩ := hcomplete _ _ _ _ hd' (Nat.lt_succ_self _)
  obtain ⟨u', hu', huw⟩ := chartMin_le (mem_chartLookup.mpr hw')
  exact Option.some.inj (hu'.symm.trans hu) ▸ huw.trans hwz

end Chart

section Algorithm

variable {p : Problem V} [DecidableRel p.Adj]

/-- Optimize without a shape restriction. For at most two vertices there
is no table to fill, and the sole possible charge is the root charge. -/
def xpOpt (d : Factors p) (hc : (queryGraph p).Connected) : Option ℚ :=
  if hn : 3 ≤ Fintype.card V then
    let l := leafLayout hc hn
    chartOpt l (quotientCharge d l)
  else some (rootCharge p univ)

theorem xpOpt_exact (d : Factors p) (hc : (queryGraph p).Connected) :
    ∃ z, xpOpt d hc = some z ∧ IsOptimumValue p z := by
  unfold xpOpt
  split
  · rename_i hn
    let l := leafLayout hc hn
    obtain ⟨s, z, hz, hs, hlo⟩ := chartOpt_exact l (quotientCharge d l)
      (full_derivation d hc l (core_nonempty hc hn))
    exact ⟨z, hz, (quotient_optimum d hc hn z).mp ⟨⟨s, hs⟩, hlo⟩⟩
  · exact ⟨_, rfl, small_optimum hc (by omega)⟩

/-- Counts of chart keys allocated and binary split tests performed, including
failed tests. Unary appends use one test per color and per visited key. -/
def xpStates (hc : (queryGraph p).Connected) : ℕ :=
  if hn : 3 ≤ Fintype.card V then (chartStates (leafLayout hc hn)).card else 0

def xpTransitions (hc : (queryGraph p).Connected) : ℕ :=
  if hn : 3 ≤ Fintype.card V then
    let l := leafLayout hc hn
    let x := (core l univ, inventory l univ)
    ∑ i ∈ range (chartRank x + 1), ∑ _ ∈ chartLayer l i, (chartStates l).card
  else 0

theorem xp_complexity (hc : (queryGraph p).Connected) (k : ℕ)
    (hk : 3 ≤ Fintype.card V → (nonLeaves (queryGraph p)).card ≤ k) :
    xpStates hc ≤ (2 * Fintype.card V) ^ k ∧
    xpTransitions hc ≤ (2 * Fintype.card V) ^ (2 * k) := by
  by_cases hn : 3 ≤ Fintype.card V
  · let l := leafLayout hc hn
    have he : (core l univ).card = Fintype.card ↥(nonLeaves (queryGraph p)) := by
      rw [Fintype.card_coe, layout_core]
    have h : (chartStates l).card ≤ (2 * Fintype.card V) ^ k := by
      refine (chartStates_card_le l (core_nonempty hc hn) he).trans (Nat.pow_le_pow_right
        (by omega) ?_)
      rw [Fintype.card_coe]
      exact hk hn
    rw [xpStates, xpTransitions, dite_eq_left hn, dite_eq_left hn, Nat.mul_comm 2 k, Nat.pow_mul]
    exact ⟨h, (chart_binary_le l _).trans (Nat.pow_le_pow_left h 2)⟩
  · simp [xpStates, xpTransitions, hn]

/-- Arbitrary nonnegative floors and factors; contraction and zeros are allowed. -/
theorem theorem_3_4_part1 (d : Factors p) (ht : (queryGraph p).IsTree) :
    (∃ z, xpOpt d ht.connected = some z ∧ IsOptimumValue p z) ∧
    xpStates ht.connected ≤ (2 * Fintype.card V) ^ (2 * matchingNumber (queryGraph p)) ∧
    xpTransitions ht.connected ≤ (2 * Fintype.card V) ^ (4 * matchingNumber (queryGraph p)) := by
  refine ⟨xpOpt_exact d ht.connected, ?_⟩
  have h := xp_complexity ht.connected (2 * matchingNumber (queryGraph p))
    (fun hn => (tree_nonLeaves_le_two_nu ht hn).trans (Nat.sub_le _ _))
  rwa [← Nat.mul_assoc, show 2 * 2 = 4 from rfl] at h

/-- The gate can be run before enumerating any quotient states. -/
def passes (p : Problem V) [DecidableRel p.Adj] (U : ℚ) : Prop :=
  (nonLeaves (queryGraph p)).card ≤ 2 * hD p U + 2 * cyclomatic p

instance passesDecidable (p : Problem V) [DecidableRel p.Adj] (U : ℚ) : Decidable (passes p U) :=
  by unfold passes; infer_instance

def xpCapped (d : Factors p) (hc : (queryGraph p).Connected) (U : ℚ) : Option ℚ :=
  if passes p U then (xpOpt d hc).filter (fun z => decide (z < U)) else none

def cappedStates (hc : (queryGraph p).Connected) (U : ℚ) : ℕ :=
  if passes p U then xpStates hc else 0

def cappedTransitions (hc : (queryGraph p).Connected) (U : ℚ) : ℕ :=
  if passes p U then xpTransitions hc else 0

private theorem passes_of_improver (d : Factors p) (hd : EdgeDominating p) {U : ℚ}
    {t : JoinTree V} (ht : IsValidPlan p t) (hu : COut p t < U) : passes p U := by
  by_cases hn : 3 ≤ Fintype.card V
  · exact strict_improver_nonLeaves_bound hd (factors_nonnegative d) hn ht hu
  · have he : nonLeaves (queryGraph p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      have h := (queryGraph p).degree_lt_card_verts v
      rw [mem_nonLeaves] at hv
      omega
    simp [passes, he]

theorem xpCapped_exact (d : Factors p) (hc : (queryGraph p).Connected) (hd : EdgeDominating p)
    (U : ℚ) :
    ((xpCapped d hc U).isSome = true ↔ ∃ t, IsValidPlan p t ∧ COut p t < U) ∧
    ∀ z, xpCapped d hc U = some z → z < U ∧ IsOptimumValue p z := by
  obtain ⟨z, hz, hopt⟩ := xpOpt_exact d hc
  have hs : ∀ w, xpCapped d hc U = some w → w < U ∧ IsOptimumValue p w := by
    intro w hw
    simp only [xpCapped, hz] at hw
    split at hw
    · simp at hw
      exact ⟨hw.2, hw.1 ▸ hopt⟩
    · contradiction
  refine ⟨⟨?_, ?_⟩, hs⟩
  · intro hy
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨h, ⟨t, ht, he⟩, _⟩ := hs w hw
    exact ⟨t, ht, he.trans_lt h⟩
  · rintro ⟨t, ht, hu⟩
    have hpass := passes_of_improver d hd ht hu
    have hlt := (hopt.2 t ht).trans_lt hu
    simp [xpCapped, hpass, hz, hlt]

/-- Exact strict-cap decision, attained optimum in the YES case, and explicit
bounds on the work of the quotient chart, including the early-rejection path. -/
theorem theorem_3_4_part2 (d : Factors p) (hc : (queryGraph p).Connected)
    (hd : EdgeDominating p) (U : ℚ) :
    ((xpCapped d hc U).isSome = true ↔ ∃ t, IsValidPlan p t ∧ COut p t < U) ∧
    (∀ z, xpCapped d hc U = some z → z < U ∧ IsOptimumValue p z) ∧
    cappedStates hc U ≤ (2 * Fintype.card V) ^ (2 * hD p U + 2 * cyclomatic p) ∧
    cappedTransitions hc U ≤ (2 * Fintype.card V) ^ (4 * hD p U + 4 * cyclomatic p) := by
  obtain ⟨hyes, hopt⟩ := xpCapped_exact d hc hd U
  refine ⟨hyes, hopt, ?_⟩
  by_cases h : passes p U
  · have hbound := xp_complexity hc (2 * hD p U + 2 * cyclomatic p) (fun _ => h)
    rw [show 2 * (2 * hD p U + 2 * cyclomatic p) = 4 * hD p U + 4 * cyclomatic p by omega] at hbound
    simpa only [cappedStates, cappedTransitions, ite_eq_left h] using hbound
  · simp [cappedStates, cappedTransitions, h]

end Algorithm

end JoinOrder.XPComplete

import JoinOrder.QueryGraph
import JoinOrder.Contraction
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Pure wings in a tree query

A wing is the highest one-cherry operand above a specified plan cherry. Its sibling
contains another cherry. Purity refers to the whole query component on the wing side
of the junction edge, not just to the operands of that join.
-/

namespace JoinOrder.PureWingSteiner

open QueryGraph (queryGraph cherries cherries_sublist_of_subtree connected_support
  reachable_delete_of_induce_connected connected_crossing_unique)
open SimpleGraph

variable {Rel : Type*} [Fintype Rel] [DecidableEq Rel]

/-- The whole-graph component of `a` after deleting the undirected edge `a—b`. -/
def cutSide {V : Type*} (G : SimpleGraph V) (a b : V) : Set V :=
  {v | (G.deleteEdges {s(a, b)}).Reachable a v}

/-- The one-cherry operand and the opposite child at its first bushy junction. -/
structure MaximalWing (t : JoinTree Rel) (e : Finset Rel) (L sibling : JoinTree Rel) : Prop where
  junction : Subtree (.join L sibling) t ∨ Subtree (.join sibling L) t
  single : cherries L = [e]
  other : 1 ≤ (cherries sibling).length

/-- A wing with the unique crossing edge oriented toward its sibling. -/
structure Wing (p : Problem Rel) (t : JoinTree Rel) (e : Finset Rel) where
  operand : JoinTree Rel
  sibling : JoinTree Rel
  maximal : MaximalWing t e operand sibling
  inside : Rel
  outside : Rel
  inside_mem : inside ∈ operand.leafSet
  outside_mem : outside ∈ sibling.leafSet
  edge : (queryGraph p).Adj inside outside
  unique_crossing : ∀ x ∈ operand.leafSet, ∀ y ∈ sibling.leafSet,
    CrossAdj p x y → x = inside ∧ y = outside

/-- The cut-side component contains exactly the given cherry from the original plan. -/
def Wing.IsPure {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (w : Wing p t e) : Prop :=
  ∀ f ∈ cherries t, (↑f : Set Rel) ⊆ cutSide (queryGraph p) w.inside w.outside ↔ f = e

omit [Fintype Rel] in
private theorem subtree_leafSet {s t : JoinTree Rel} (hs : Subtree s t) :
    s.leafSet ⊆ t.leafSet := by
  induction hs with
  | refl => exact Finset.Subset.rfl
  | left _ ih => rw [JoinTree.leafSet_join]; exact ih.trans Finset.subset_union_left
  | right _ ih => rw [JoinTree.leafSet_join]; exact ih.trans Finset.subset_union_right

omit [Fintype Rel] [DecidableEq Rel] in
private theorem subtree_join_cases {s l r : JoinTree Rel} (h : Subtree s (.join l r)) :
    s = .join l r ∨ Subtree s l ∨ Subtree s r := by
  cases h with
  | refl => exact Or.inl rfl
  | left h => exact Or.inr (Or.inl h)
  | right h => exact Or.inr (Or.inr h)

omit [Fintype Rel] in
private theorem cherries_join_of_two {l r : JoinTree Rel}
    (h : 2 ≤ (cherries (.join l r)).length) :
    cherries (.join l r) = cherries l ++ cherries r := by
  cases l <;> cases r
  · change 2 ≤ 1 at h
    omega
  all_goals rfl

omit [Fintype Rel] in
private theorem cherries_join_of_child {l r : JoinTree Rel}
    (h : 1 ≤ (cherries l).length ∨ 1 ≤ (cherries r).length) :
    cherries (.join l r) = cherries l ++ cherries r := by
  cases l <;> cases r
  · change 1 ≤ 0 ∨ 1 ≤ 0 at h
    omega
  all_goals rfl

private theorem eq_singleton_of_mem_length_lt_two {α : Type*} {l : List α} {a : α}
    (ha : a ∈ l) (hlen : l.length < 2) : l = [a] := by
  have hpos := List.length_pos_of_mem ha
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  simpa [eq_comm] using ha

omit [Fintype Rel] in
/-- Above each cherry of a plan with at least two cherries there is a first bushy junction. -/
theorem exists_maximalWing {t : JoinTree Rel} {e : Finset Rel}
    (he : e ∈ cherries t) (htwo : 2 ≤ (cherries t).length) :
    ∃ L sibling, MaximalWing t e L sibling := by
  induction t with
  | leaf a => simp [cherries] at he
  | join l r ihl ihr =>
      have hc := cherries_join_of_two htwo
      rw [hc, List.length_append] at htwo
      rw [hc, List.mem_append] at he
      rcases he with he | he
      · by_cases hl : 2 ≤ (cherries l).length
        · obtain ⟨L, s, hw⟩ := ihl he hl
          exact ⟨L, s, ⟨hw.junction.elim (fun h => Or.inl (.left h))
            (fun h => Or.inr (.left h)), hw.single, hw.other⟩⟩
        · exact ⟨l, r, ⟨Or.inl (.refl _), eq_singleton_of_mem_length_lt_two he (by omega),
            by omega⟩⟩
      · by_cases hr : 2 ≤ (cherries r).length
        · obtain ⟨L, s, hw⟩ := ihr he hr
          exact ⟨L, s, ⟨hw.junction.elim (fun h => Or.inl (.right h))
            (fun h => Or.inr (.right h)), hw.single, hw.other⟩⟩
        · exact ⟨r, l, ⟨Or.inr (.refl _), eq_singleton_of_mem_length_lt_two he (by omega),
            by omega⟩⟩

omit [Fintype Rel] in
private theorem cherry_support {t : JoinTree Rel} {e : Finset Rel} (he : e ∈ cherries t) :
    e.Nonempty ∧ e ⊆ t.leafSet := by
  induction t with
  | leaf a => simp [cherries] at he
  | join l r ihl ihr =>
      rw [JoinTree.leafSet_join]
      cases l <;> cases r
      · rename_i a b
        change e ∈ [{a, b}] at he
        have heq : e = {a, b} := by simpa using he
        subst e
        simp [Finset.singleton_union]
      all_goals
        change e ∈ cherries _ ++ cherries _ at he
        rcases List.mem_append.mp he with he | he
        · exact ⟨(ihl he).1, (ihl he).2.trans Finset.subset_union_left⟩
        · exact ⟨(ihr he).1, (ihr he).2.trans Finset.subset_union_right⟩

omit [Fintype Rel] in
private theorem subtree_nesting {a b t : JoinTree Rel} (hn : t.leaves.Nodup)
    (ha : Subtree a t) (hb : Subtree b t) :
    Subtree a b ∨ Subtree b a ∨ Disjoint a.leafSet b.leafSet := by
  induction t with
  | leaf v => cases hb; exact Or.inl ha
  | join l r il ir =>
      rcases subtree_join_cases ha with rfl | ha | ha
      · exact Or.inr (Or.inl hb)
      · rcases subtree_join_cases hb with rfl | hb | hb
        · exact Or.inl (.left ha)
        · exact il (List.nodup_append.mp hn).1 ha hb
        · exact Or.inr (Or.inr ((children_leafSets_disjoint l r hn).mono
            (subtree_leafSet ha) (subtree_leafSet hb)))
      · rcases subtree_join_cases hb with rfl | hb | hb
        · exact Or.inl (.right ha)
        · exact Or.inr (Or.inr ((children_leafSets_disjoint l r hn).symm.mono
            (subtree_leafSet ha) (subtree_leafSet hb)))
        · exact ir (List.nodup_append.mp hn).2.1 ha hb

omit [Fintype Rel] [DecidableEq Rel] in
private theorem subtree_trans {a b t : JoinTree Rel} (ha : Subtree a b) (hb : Subtree b t) :
    Subtree a t := by
  induction hb with
  | refl => exact ha
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

omit [Fintype Rel] in
/-- The maximal operand is a subtree of the original plan. -/
theorem MaximalWing.operand_subtree {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) : Subtree L t :=
  w.junction.elim (subtree_trans (.left (.refl _))) (subtree_trans (.right (.refl _)))

omit [Fintype Rel] in
/-- The opposite operand is also a subtree of the original plan. -/
theorem MaximalWing.sibling_subtree {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) : Subtree r t :=
  w.junction.elim (subtree_trans (.right (.refl _))) (subtree_trans (.left (.refl _)))

omit [Fintype Rel] in
/-- The two operands at a wing's junction are disjoint. -/
theorem MaximalWing.separated {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) (hn : t.leaves.Nodup) : Disjoint L.leafSet r.leafSet :=
  w.junction.elim (fun h => children_leafSets_disjoint L r (subtree_nodup h hn))
    (fun h => (children_leafSets_disjoint r L (subtree_nodup h hn)).symm)

omit [Fintype Rel] in
/-- The maximal one-cherry operand is linear: it has no bushy join. -/
theorem MaximalWing.not_bushy {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) : ¬ IsBushy L := by
  rw [QueryGraph.bushy_iff_two_cherries, w.single]
  simp

omit [Fintype Rel] in
private theorem cherry_overlap {l r : JoinTree Rel} {e : Finset Rel}
    (hl : e ∈ cherries l) (hr : e ∈ cherries r) : ¬ Disjoint l.leafSet r.leafSet := by
  obtain ⟨⟨v, hv⟩, hL⟩ := cherry_support hl
  exact fun h => Finset.disjoint_left.mp h (hL hv) ((cherry_support hr).2 hv)

omit [Fintype Rel] in
private theorem subtree_of_shared_cherry {a b t : JoinTree Rel} {e : Finset Rel}
    (hn : t.leaves.Nodup) (ha : Subtree a t) (hb : Subtree b t)
    (hea : e ∈ cherries a) (heb : e ∈ cherries b)
    (hlt : (cherries a).length < (cherries b).length) : Subtree a b := by
  rcases subtree_nesting hn ha hb with h | h | h
  · exact h
  · exact (Nat.not_le_of_lt hlt (cherries_sublist_of_subtree h).length_le).elim
  · exact (cherry_overlap hea heb h).elim

omit [Fintype Rel] in
private theorem subtree_in_cherry_child {a l r : JoinTree Rel} {e : Finset Rel}
    (hn : (l.join r).leaves.Nodup) (ha : Subtree a (l.join r)) (he : e ∈ cherries a)
    (hlt : (cherries a).length < (cherries (l.join r)).length) :
    (e ∈ cherries l → Subtree a l) ∧ (e ∈ cherries r → Subtree a r) := by
  rcases subtree_join_cases ha with rfl | hl | hr
  · exact (Nat.lt_irrefl _ hlt).elim
  · exact ⟨fun _ => hl, fun her => (cherry_overlap ((cherries_sublist_of_subtree hl).subset he) her
      (children_leafSets_disjoint l r hn)).elim⟩
  · exact ⟨fun hel => (cherry_overlap hel ((cherries_sublist_of_subtree hr).subset he)
      (children_leafSets_disjoint l r hn)).elim, fun _ => hr⟩

omit [Fintype Rel] in
private theorem wing_join_cherries {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) :
    2 ≤ (cherries (L.join r)).length ∧ 2 ≤ (cherries (r.join L)).length := by
  have hL : 1 ≤ (cherries L).length := by simp [w.single]
  rw [cherries_join_of_child (Or.inl hL), cherries_join_of_child (Or.inr hL),
    List.length_append, List.length_append, w.single]
  simp only [List.length_singleton]
  have hOther := w.other
  omega

omit [Fintype Rel] in
private theorem below_junction {a l r t : JoinTree Rel} {e : Finset Rel}
    (hn : t.leaves.Nodup) (hj : Subtree (l.join r) t) (ha : Subtree a t)
    (hea : cherries a = [e]) (hj₂ : 2 ≤ (cherries (l.join r)).length) :
    (e ∈ cherries l → Subtree a l) ∧ (e ∈ cherries r → Subtree a r) := by
  have he : e ∈ cherries a := by simp [hea]
  have hlt : (cherries a).length < (cherries (l.join r)).length := by
    rw [hea, List.length_singleton]
    omega
  have select (hmem : e ∈ cherries l ∨ e ∈ cherries r) :=
    subtree_in_cherry_child (subtree_nodup hj hn)
      (subtree_of_shared_cherry hn ha hj he (by rwa [cherries_join_of_two hj₂, List.mem_append]) hlt) he hlt
  exact ⟨fun hel => (select (Or.inl hel)).1 hel, fun her => (select (Or.inr her)).2 her⟩

omit [Fintype Rel] in
/-- Every one-cherry subtree carrying this seed is below its maximal operand. -/
theorem MaximalWing.contains {t L r a : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) (hn : t.leaves.Nodup) (ha : Subtree a t)
    (he : cherries a = [e]) : Subtree a L := by
  have heL : e ∈ cherries L := by simp [w.single]
  rcases w.junction with h | h
  · exact (below_junction hn h ha he (wing_join_cherries w).1).1 heL
  · exact (below_junction hn h ha he (wing_join_cherries w).2).2 heL

omit [Fintype Rel] in
/-- Distinct seed wings do not overlap in the original plan. -/
theorem MaximalWing.disjoint {t L r L' r' : JoinTree Rel} {e f : Finset Rel}
    (hn : t.leaves.Nodup) (w : MaximalWing t e L r) (w' : MaximalWing t f L' r')
    (hef : e ≠ f) : Disjoint L.leafSet L'.leafSet := by
  rcases subtree_nesting hn (w.operand_subtree) (w'.operand_subtree) with h | h | h
  · have hm := (cherries_sublist_of_subtree h).subset (show e ∈ cherries L by simp [w.single])
    exact (hef (by simpa [w'.single] using hm)).elim
  · have hm := (cherries_sublist_of_subtree h).subset (show f ∈ cherries L' by simp [w'.single])
    exact (hef.symm (by simpa [w.single] using hm)).elim
  · exact h

omit [Fintype Rel] in
/-- A seed occurring in the sibling has its entire maximal operand in the sibling. -/
theorem MaximalWing.sibling_contains {t L r L' r' : JoinTree Rel} {e f : Finset Rel}
    (hn : t.leaves.Nodup) (w : MaximalWing t e L r) (w' : MaximalWing t f L' r')
    (hf : f ∈ cherries r) : Subtree L' r := by
  rcases w.junction with h | h
  · exact (below_junction hn h (w'.operand_subtree) w'.single (wing_join_cherries w).1).2 hf
  · exact (below_junction hn h (w'.operand_subtree) w'.single (wing_join_cherries w).2).1 hf

variable {V I : Type*}

private theorem dist_lt_of_cut_crossing {G : SimpleGraph V} (hG : G.Connected)
    {r v x y : V} (hcross : ¬ (G.deleteEdges {s(x, y)}).Reachable r v) (hyv : y ≠ v) :
    G.dist r y < G.dist r v := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r v
  have hy : y ∈ p.support := p.snd_mem_support_of_mem_edges
    (p.mem_edges_of_not_reachable_deleteEdges hcross)
  rw [← hp]
  exact (G.dist_le (p.takeUntil y hy)).trans_lt (p.length_takeUntil_lt_length hy hyv)

private theorem exists_pureWing_away [Fintype V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} (hG : G.IsTree) (A : I → Set V) (a b : I → V)
    (hA : ∀ i, (G.induce (A i)).Connected)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i) (hab : ∀ i, G.Adj (a i) (b i))
    (hw : ∀ i, ∃ j, j ≠ i ∧ A j ⊆ cutSide G (b i) (a i)) (r : V) :
    ∃ i, r ∉ A i ∧ ∀ k, k ≠ i → A k ⊆ cutSide G (b i) (a i) := by
  classical
  have hmin (i : I) : ∃ v ∈ A i, ∀ w ∈ A i, G.dist r v ≤ G.dist r w :=
    Set.exists_min_image (A i) (G.dist r) (A i).toFinite ⟨a i, ha i⟩
  choose nearest hnearest hminimal using hmin
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => G.dist r (nearest j)) Finset.univ_nonempty

  -- A shortest walk crossing the designated edge visits `a i` before reaching another operand.
  have hreach (j : I) (hji : j ≠ i) :
      (G.deleteEdges {s(b i, a i)}).Reachable r (nearest j) := by
    by_contra hcut
    have hne : a i ≠ nearest j := by
      intro heq
      exact (Set.disjoint_left.mp (hd hji) (hnearest j)) (heq ▸ ha i)
    exact (not_lt_of_ge (hmax j (Finset.mem_univ _)))
      ((hminimal i (a i) (ha i)).trans_lt (dist_lt_of_cut_crossing hG.connected hcut hne))
  have hr : (G.deleteEdges {s(b i, a i)}).Reachable (b i) r := by
    obtain ⟨j, hji, hj⟩ := hw i
    have hbj : (G.deleteEdges {s(b i, a i)}).Reachable (b i) (nearest j) := hj (hnearest j)
    exact hbj.trans (hreach j hji).symm
  refine ⟨i, ?_, ?_⟩
  · intro hri
    have hlocal := reachable_delete_of_induce_connected (hA i)
      (fun h => hb i h.1) (ha i) hri (y := a i)
    have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic (hab i).symm
    exact (SimpleGraph.isBridge_iff.mp hbridge) (hr.trans hlocal.symm)
  · intro j hji v hv
    have haj : a i ∉ A j := Set.disjoint_left.mp (hd hji.symm) (ha i)
    exact (hr.trans (hreach j hji)).trans (reachable_delete_of_induce_connected
      (hA j) (fun h => haj h.2) (hnearest j) hv)

/-- There are two operands whose designated edge separates them from every other operand. -/
theorem exists_two_pureWings [Fintype V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} (hG : G.IsTree) (A : I → Set V) (a b : I → V)
    (hA : ∀ i, (G.induce (A i)).Connected)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ i, a i ∈ A i) (hb : ∀ i, b i ∉ A i) (hab : ∀ i, G.Adj (a i) (b i))
    (hw : ∀ i, ∃ j, j ≠ i ∧ A j ⊆ cutSide G (b i) (a i)) :
    ∃ i j, i ≠ j ∧ (∀ k, k ≠ i → A k ⊆ cutSide G (b i) (a i)) ∧
      (∀ k, k ≠ j → A k ⊆ cutSide G (b j) (a j)) := by
  let k : I := Classical.choice inferInstance
  obtain ⟨i, -, hi⟩ := exists_pureWing_away hG A a b hA hd ha hb hab hw (a k)
  obtain ⟨j, hji, hj⟩ := exists_pureWing_away hG A a b hA hd ha hb hab hw (a i)
  exact ⟨i, j, fun hij => hji (hij ▸ ha i), hi, hj⟩

private theorem connected_subset_cutSide {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (hc : (G.induce s).Connected) (ha : a ∈ s) (hb : b ∉ s) : s ⊆ cutSide G a b := by
  intro v hv
  exact reachable_delete_of_induce_connected hc (fun h => hb h.2) ha hv

private theorem cutSides_disjoint {V : Type*} {G : SimpleGraph V} {a b : V}
    (hG : G.IsAcyclic) (hab : G.Adj a b) : Disjoint (cutSide G a b) (cutSide G b a) := by
  apply Set.disjoint_left.mpr
  intro v hav hbv
  change (G.deleteEdges {s(a, b)}).Reachable a v at hav
  change (G.deleteEdges {s(b, a)}).Reachable b v at hbv
  rw [← Sym2.eq_swap (a := a) (b := b)] at hbv
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hab) (hav.trans hbv.symm)

private theorem has_crossing {p : Problem Rel} {t L r : JoinTree Rel} {e : Finset Rel}
    (w : MaximalWing t e L r) (ht : NoCrossProducts p t) :
    HasCrossingEdge p L.leafSet r.leafSet := by
  rcases w.junction with h | h
  · exact (subtree_noCrossProducts h ht).1
  · obtain ⟨b, hb, a, ha, hab⟩ := (subtree_noCrossProducts h ht).1
    exact ⟨a, ha, b, hb, hab.symm⟩

private theorem connected_subtree {p : Problem Rel} {t s : JoinTree Rel}
    (ht : IsValidPlan p t) (hs : Subtree s t) :
    ((queryGraph p).induce (↑s.leafSet : Set Rel)).Connected :=
  connected_support (subtree_nodup hs ht.1.1) (subtree_noCrossProducts hs ht.2)

private theorem nonempty_wing {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (ht : IsValidPlan p t) (hG : (queryGraph p).IsAcyclic)
    (he : e ∈ cherries t) (htwo : 2 ≤ (cherries t).length) : Nonempty (Wing p t e) := by
  obtain ⟨L, r, w⟩ := exists_maximalWing he htwo
  obtain ⟨a, ha, b, hb, hab⟩ := has_crossing w ht.2
  have hd := w.separated ht.1.1
  have adj {x y : Rel} (hx : x ∈ L.leafSet) (hy : y ∈ r.leafSet) (h : CrossAdj p x y) :
      (queryGraph p).Adj x y := ⟨fun heq => Finset.disjoint_left.mp hd hx (heq.symm ▸ hy), h⟩
  exact ⟨⟨L, r, w, a, b, ha, hb, adj ha hb hab, fun x hx y hy h =>
    connected_crossing_unique hG (connected_subtree ht (w.operand_subtree))
      (connected_subtree ht w.sibling_subtree) (Finset.disjoint_coe.mpr hd)
      ha hb (adj ha hb hab) hx hy (adj hx hy h)⟩⟩

/-- The operand stays in its side of the junction-edge cut. -/
theorem Wing.operand_subset_cutSide {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (w : Wing p t e) (ht : IsValidPlan p t) :
    (↑w.operand.leafSet : Set Rel) ⊆ cutSide (queryGraph p) w.inside w.outside :=
  connected_subset_cutSide (connected_subtree ht (w.maximal.operand_subtree)) w.inside_mem
    (fun h => Finset.disjoint_left.mp (w.maximal.separated ht.1.1) h w.outside_mem)

/-- The sibling stays on the opposite side of the same cut. -/
theorem Wing.sibling_subset_cutSide {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (w : Wing p t e) (ht : IsValidPlan p t) :
    (↑w.sibling.leafSet : Set Rel) ⊆ cutSide (queryGraph p) w.outside w.inside :=
  connected_subset_cutSide (connected_subtree ht w.maximal.sibling_subtree) w.outside_mem
    (fun h => Finset.disjoint_left.mp (w.maximal.separated ht.1.1) w.inside_mem h)

private theorem Wing.pure_of_others {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (w : Wing p t e) (ht : IsValidPlan p t) (hG : (queryGraph p).IsAcyclic)
    (hothers : ∀ f ∈ cherries t, f ≠ e →
      (↑f : Set Rel) ⊆ cutSide (queryGraph p) w.outside w.inside) : w.IsPure := by
  intro f hf
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := (cherry_support hf).1
    exact Set.disjoint_left.mp (cutSides_disjoint hG w.edge) (h hv) (hothers f hf hne hv)
  · rintro rfl v hv
    have he : f ∈ cherries w.operand := by simp [w.maximal.single]
    exact w.operand_subset_cutSide ht ((cherry_support he).2 hv)

/-- Seeds of the complete original plan, identified by their unordered query edge. -/
abbrev Seed (t : JoinTree Rel) := ↥(cherries t).toFinset

/-- Maximal operands for all seeds are connected and disjoint. Every designated junction edge
    leads to another operand, and at least two of these cuts isolate a single original seed. -/
theorem exists_wingFamily_with_two_pure {p : Problem Rel} {t : JoinTree Rel}
    (ht : IsValidPlan p t) (hG : (queryGraph p).IsTree) (htwo : 2 ≤ (cherries t).length) :
    ∃ wing : ∀ i : Seed t, Wing p t i.val,
      (∀ i, ((queryGraph p).induce (↑(wing i).operand.leafSet : Set Rel)).Connected) ∧
      Pairwise (fun i j => Disjoint (wing i).operand.leafSet (wing j).operand.leafSet) ∧
      (∀ i, ∃ j, j ≠ i ∧ Subtree (wing j).operand (wing i).sibling ∧
        (↑(wing j).operand.leafSet : Set Rel) ⊆
          cutSide (queryGraph p) (wing i).outside (wing i).inside) ∧
      ∃ i j : Seed t, i ≠ j ∧ (wing i).IsPure ∧ (wing j).IsPure := by
  classical
  let : Nonempty (Seed t) := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (l := cherries t) (by intro h; simp [h] at htwo)
    exact ⟨⟨e, List.mem_toFinset.mpr he⟩⟩
  let wing (i : Seed t) : Wing p t i.val :=
    Classical.choice (nonempty_wing ht hG.isAcyclic (List.mem_toFinset.mp i.property) htwo)
  have connected (i : Seed t) := connected_subtree ht (wing i).maximal.operand_subtree
  have separate : Pairwise (fun i j : Seed t => Disjoint (wing i).operand.leafSet
      (wing j).operand.leafSet) := fun _ _ h =>
    MaximalWing.disjoint ht.1.1 (wing _).maximal (wing _).maximal (fun eq => h (Subtype.ext eq))
  have heads (i : Seed t) : ∃ j : Seed t, j ≠ i ∧ Subtree (wing j).operand (wing i).sibling ∧
      (↑(wing j).operand.leafSet : Set Rel) ⊆
        cutSide (queryGraph p) (wing i).outside (wing i).inside := by
    let w := wing i
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (l := cherries w.sibling) (by
      intro h; simpa [h] using w.maximal.other)
    have hfi : f ≠ i.val := by
      rintro rfl
      exact cherry_overlap (by simp [w.maximal.single]) hf (w.maximal.separated ht.1.1)
    let j : Seed t := ⟨f, List.mem_toFinset.mpr
      ((cherries_sublist_of_subtree w.maximal.sibling_subtree).subset hf)⟩
    have hs : Subtree (wing j).operand w.sibling := w.maximal.sibling_contains ht.1.1 (wing j).maximal hf
    exact ⟨j, fun h => hfi (congrArg Subtype.val h), hs,
      fun _ hv => w.sibling_subset_cutSide ht (subtree_leafSet hs hv)⟩
  let A (i : Seed t) : Set Rel := ↑(wing i).operand.leafSet
  have hout (i : Seed t) : (wing i).outside ∉ A i := fun h =>
    Finset.disjoint_left.mp ((wing i).maximal.separated ht.1.1) h (wing i).outside_mem
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_pureWings hG A (fun k => (wing k).inside)
    (fun k => (wing k).outside) connected (fun _ _ h => Finset.disjoint_coe.mpr (separate h))
    (fun k => (wing k).inside_mem) hout (fun k => (wing k).edge) (fun k => by
      obtain ⟨m, hm, _, hc⟩ := heads k
      exact ⟨m, hm, hc⟩)
  have pure (k : Seed t) (hk : ∀ m : Seed t, m ≠ k → A m ⊆
      cutSide (queryGraph p) (wing k).outside (wing k).inside) : (wing k).IsPure := by
    apply (wing k).pure_of_others ht hG.isAcyclic
    intro f hf hne v hv
    let m : Seed t := ⟨f, List.mem_toFinset.mpr hf⟩
    have hm : f ∈ cherries (wing m).operand := by simp [(wing m).maximal.single, m]
    exact hk m (fun h => hne (congrArg Subtype.val h)) ((cherry_support hm).2 hv)
  exact ⟨wing, connected, separate, heads, i, j, hij, pure i hi, pure j hj⟩

/-- A tree plan splits the actual query edges at every join. -/
theorem treeEdgeSplit_of_valid {p : Problem Rel} (tree : (queryGraph p).IsTree)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    QueryGraph.TreeEdgeSplit (QueryGraph.queryEdges p) t :=
  QueryGraph.treeEdgeSplit_of_isAcyclic tree.isAcyclic hn hc

/-! ## One-wing contraction and exact cherry inventory -/

open Contraction (expand contract LegalPartition expandSupport)

/-- One synthetic relation, plus exactly the original relations outside the operand. -/
abbrev MinorRel (L : JoinTree Rel) := Option {a : Rel // a ∉ L.leafSet}

def operand (L : JoinTree Rel) : MinorRel L → JoinTree Rel
  | none => L
  | some a => .leaf a.val

theorem operand_partition {p : Problem Rel} {L : JoinTree Rel}
    (hn : L.leaves.Nodup) (hc : NoCrossProducts p L) : LegalPartition p (operand L) := by
  classical
  constructor
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rename_i b; simpa [operand] using b.property
    · rename_i a; simpa [operand] using a.property
    · simpa [operand, Subtype.ext_iff] using hij
  · apply Finset.eq_univ_of_forall
    intro a
    by_cases ha : a ∈ L.leafSet
    · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_univ _, ha⟩
    · exact Finset.mem_biUnion.mpr ⟨some ⟨a, ha⟩, Finset.mem_univ _, by simp [operand]⟩
  · rintro (_ | a)
    · exact hn
    · simp [operand]
  · rintro (_ | a)
    · exact hc
    · trivial

private def cleanPair {α : Type*} : JoinTree (Option α) → JoinTree (Option α) → Prop
  | .leaf a, .leaf b => a ≠ none ∧ b ≠ none
  | _, _ => True

/-- No cherry in the minor may include the synthetic vertex. It is an ordinary
    singleton at every other join. -/
def NoSyntheticCherry {α : Type*} : JoinTree (Option α) → Prop
  | .leaf _ => True
  | .join l r => cleanPair l r ∧ NoSyntheticCherry l ∧ NoSyntheticCherry r

omit [Fintype Rel] in
private theorem cherryMultiset_expand {L : JoinTree Rel} (m : JoinTree (MinorRel L))
    (hs : NoSyntheticCherry m) :
    (cherries (expand (operand L) m) : Multiset (Finset Rel)) =
      Multiset.map (expandSupport (operand L)) (cherries m) +
        m.leaves.count none • Multiset.ofList (cherries L) := by
  induction m with
  | leaf i => cases i <;> simp [expand, operand, cherries]
  | join l r ihl ihr =>
    simp only [expand, cherries, ← Multiset.coe_add, Multiset.map_add, ihl hs.2.1, ihr hs.2.2,
      JoinTree.leaves_join, List.count_append, add_smul]
    rw [add_add_add_comm (Multiset.map _ (Multiset.ofList (cherries l))), ← add_assoc]
    congr 2
    cases l with
    | join a b => rfl
    | leaf a =>
      cases r with
      | join c d => cases a with | none => cases L <;> rfl | some a => rfl
      | leaf b =>
        obtain ⟨ha, hb⟩ : a ≠ none ∧ b ≠ none := hs.1
        obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp ha
        obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hb
        change (↑([{a.val, b.val}] : List (Finset Rel)) : Multiset (Finset Rel)) =
          ↑([expandSupport (operand L) {some a, some b}] : List _)
        simp [expandSupport, operand, Finset.singleton_union]

private theorem count_synthetic {L : JoinTree Rel} {m : JoinTree (MinorRel L)} (h : IsFullPlan m) :
    m.leaves.count none = 1 := by
  exact List.count_eq_one_of_mem h.1 (List.mem_toFinset.mp (show none ∈ m.leafSet by simp [h.2]))

private theorem full_cherryMultiset_expand {L : JoinTree Rel} {m : JoinTree (MinorRel L)}
    (hf : IsFullPlan m) (hs : NoSyntheticCherry m) :
    (cherries (expand (operand L) m) : Multiset (Finset Rel)) =
      Multiset.map (expandSupport (operand L)) (cherries m) + (cherries L : Multiset (Finset Rel)) := by
  rw [cherryMultiset_expand m hs, count_synthetic hf, one_smul]

theorem expand_cherry_count {L : JoinTree Rel} {m : JoinTree (MinorRel L)}
    (hfull : IsFullPlan m) (hsafe : NoSyntheticCherry m) :
    (cherries (expand (operand L) m)).length = (cherries m).length + (cherries L).length := by
  simpa using congrArg Multiset.card (full_cherryMultiset_expand hfull hsafe)

/-- The synthetic vertex contributes the internal cost of its operand once,
    independently of where it is joined in the minor. -/
theorem expand_minor_cost (p : Problem Rel) (L : JoinTree Rel) {m : JoinTree (MinorRel L)}
    (hfull : IsFullPlan m) :
    COut p (expand (operand L) m) = COut (contract p (operand L)) m + COut p L := by
  have sum_eq (vs : List (MinorRel L)) : (vs.map fun i => COut p (operand L i)).sum =
      (vs.count none : Rat) * COut p L := by
    induction vs with
    | nil => simp
    | cons a vs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases a <;> simp [operand, add_mul, add_comm]
  rw [Contraction.expand_cost, sum_eq, count_synthetic hfull]
  simp

private def label (L : JoinTree Rel) (a : Rel) : MinorRel L :=
  if ha : a ∈ L.leafSet then none else some ⟨a, ha⟩

omit [Fintype Rel] in
private theorem outside {L : JoinTree Rel} (s : JoinTree Rel) (hd : Disjoint s.leafSet L.leafSet) :
    expand (operand L) (s.map (label L)) = s ∧ NoSyntheticCherry (s.map (label L)) := by
  induction s with
  | leaf a =>
    have ha : a ∉ L.leafSet := by simpa using hd
    simp [JoinTree.map, expand, operand, label, ha, NoSyntheticCherry]
  | join a b iha ihb =>
    rw [JoinTree.leafSet_join, Finset.disjoint_union_left] at hd
    obtain ⟨ha, ha'⟩ := iha hd.1
    obtain ⟨hb, hb'⟩ := ihb hd.2
    refine ⟨congrArg₂ JoinTree.join ha hb, ?_, ha', hb'⟩
    cases a with
    | join _ _ => trivial
    | leaf v =>
      cases b with
      | join _ _ => trivial
      | leaf w =>
        have hv : v ∉ L.leafSet := by simpa using hd.1
        have hw : w ∉ L.leafSet := by simpa using hd.2
        simp [JoinTree.map, cleanPair, label, hv, hw]

omit [Fintype Rel] in
private theorem extend_minor {L s t : JoinTree Rel} (h : Subtree s t) (hn : t.leaves.Nodup)
    (hL : L.leafSet ⊆ s.leafSet) (u : JoinTree (MinorRel L)) (hu : expand (operand L) u = s)
    (hs : NoSyntheticCherry u) (hjoin : ∃ a b, u = .join a b) :
    ∃ m : JoinTree (MinorRel L), expand (operand L) m = t ∧ NoSyntheticCherry m ∧ ∃ a b, m = .join a b := by
  induction h with
  | refl => exact ⟨u, hu, hs, hjoin⟩
  | @left l r h ih =>
    obtain ⟨m, hm, hs, a, b, rfl⟩ := ih (List.nodup_append.mp hn).1
    have hd := (children_leafSets_disjoint l r hn).symm.mono Finset.Subset.rfl (hL.trans (subtree_leafSet h))
    obtain ⟨hr, hr'⟩ := outside r hd
    exact ⟨.join (.join a b) (r.map (label L)), congrArg₂ JoinTree.join hm hr, ⟨trivial, hs, hr'⟩, _, _, rfl⟩
  | @right l r h ih =>
    obtain ⟨m, hm, hs, a, b, rfl⟩ := ih (List.nodup_append.mp hn).2.1
    have hd := (children_leafSets_disjoint l r hn).mono Finset.Subset.rfl (hL.trans (subtree_leafSet h))
    obtain ⟨hl, hl'⟩ := outside l hd
    exact ⟨.join (l.map (label L)) (.join a b), congrArg₂ JoinTree.join hl hm,
      ⟨by cases l <;> trivial, hl', hs⟩, _, _, rfl⟩

/-- Contracting an actual operand at a join with a nonleaf sibling produces a
    minor in which the synthetic relation is not incident to a new cherry. -/
theorem contract_at_junction {p : Problem Rel} {L s t : JoinTree Rel}
    (ht : IsValidPlan p t) (hj : Subtree (.join L s) t ∨ Subtree (.join s L) t)
    (hs : ∃ a b, s = .join a b) :
    ∃ m : JoinTree (MinorRel L), expand (operand L) m = t ∧
      IsValidPlan (contract p (operand L)) m ∧ NoSyntheticCherry m := by
  obtain ⟨a, b, rfl⟩ := hs
  have finish {u : JoinTree Rel} (hu : Subtree u t) (hL : Subtree L u)
      (m : JoinTree (MinorRel L)) (he : expand (operand L) m = u) (hc : NoSyntheticCherry m)
      (hm : ∃ a b, m = .join a b) :
      ∃ v : JoinTree (MinorRel L), expand (operand L) v = t ∧ IsValidPlan (contract p (operand L)) v ∧ NoSyntheticCherry v := by
    obtain ⟨v, hv, hv', _⟩ := extend_minor hu ht.1.1 (subtree_leafSet hL) m he hc hm
    have hLt := subtree_trans hL hu
    have part := operand_partition (subtree_nodup hLt ht.1.1) (subtree_noCrossProducts hLt ht.2)
    exact ⟨v, hv, (Contraction.expand_valid_iff part v).mp (hv ▸ ht), hv'⟩

  rcases hj with hj | hj
  · obtain ⟨he, hc⟩ := outside (.join a b) (children_leafSets_disjoint _ _ (subtree_nodup hj ht.1.1)).symm
    apply finish hj (.left (.refl L)) (.join (.leaf none) ((JoinTree.join a b).map (label L)))
    · exact congrArg (JoinTree.join L) he
    · exact ⟨trivial, trivial, hc⟩
    · exact ⟨_, _, rfl⟩
  · obtain ⟨he, hc⟩ := outside (.join a b) (children_leafSets_disjoint _ _ (subtree_nodup hj ht.1.1))
    apply finish hj (.right (.refl L)) (.join ((JoinTree.join a b).map (label L)) (.leaf none))
    · exact congrArg (fun x => JoinTree.join x L) he
    · exact ⟨trivial, hc, trivial⟩
    · exact ⟨_, _, rfl⟩

/-- The reconstruction of seed identities uses the original seed inside the wing
    and the surviving pairs of ordinary vertices in the minor. -/
def seedsFromMinor (L : JoinTree Rel) (m : JoinTree (MinorRel L)) : Finset (Finset Rel) :=
  (cherries L).toFinset ∪ (cherries m).toFinset.image (expandSupport (operand L))

theorem expand_seed_inventory {L : JoinTree Rel} {m : JoinTree (MinorRel L)}
    (hf : IsFullPlan m) (hs : NoSyntheticCherry m) :
    (cherries (expand (operand L) m)).toFinset = seedsFromMinor L m := by
  simpa only [seedsFromMinor, Multiset.toFinset_add, Multiset.toFinset_map, List.toFinset_coe,
    Finset.union_comm] using
    congrArg Multiset.toFinset (full_cherryMultiset_expand hf hs)

/-- Feasible costs in the `h`-cherry class. `keep` can prescribe an exact matching,
    or be constantly true for the unrestricted `h`-cherry optimum. -/
def sourceCosts (p : Problem Rel) (h : Nat) (keep : Finset (Finset Rel) → Prop) : Set Rat :=
  {z | ∃ t, IsValidPlan p t ∧ (cherries t).length = h ∧ keep (cherries t).toFinset ∧ COut p t = z}

/-- Costs enumerated entirely on the minor and the one fixed operand. In particular
    the feasibility test uses the minor's seed inventory, not an expanded source plan. -/
def minorCosts (p : Problem Rel) (k : Nat) (keep : Finset (Finset Rel) → Prop)
    (eligible : Finset (Finset Rel) → JoinTree Rel → Prop) : Set Rat :=
  {z | ∃ (L : JoinTree Rel) (m : JoinTree (MinorRel L)),
    L.leaves.Nodup ∧ NoCrossProducts p L ∧ (cherries L).length = 1 ∧
    IsValidPlan (contract p (operand L)) m ∧ NoSyntheticCherry m ∧ (cherries m).length = k ∧
    keep (seedsFromMinor L m) ∧ eligible (seedsFromMinor L m) L ∧
    COut (contract p (operand L)) m + COut p L = z}

private theorem costs_eq_of_junction_cover {p : Problem Rel} {k : Nat}
    {keep : Finset (Finset Rel) → Prop} {eligible : Finset (Finset Rel) → JoinTree Rel → Prop}
    (cover : ∀ t, IsValidPlan p t → (cherries t).length = k + 1 → keep (cherries t).toFinset →
      ∃ L s, (Subtree (.join L s) t ∨ Subtree (.join s L) t) ∧ (cherries L).length = 1 ∧
        1 ≤ (cherries s).length ∧ eligible (cherries t).toFinset L) :
    sourceCosts p (k + 1) keep = minorCosts p k keep eligible := by
  ext z
  constructor
  · rintro ⟨t, ht, hk, hkeep, rfl⟩
    obtain ⟨L, s, hj, hL, hs, he⟩ := cover t ht hk hkeep
    have hsj : ∃ a b, s = .join a b := by
      cases s with
      | leaf i => simp [cherries] at hs
      | join a b => exact ⟨_, _, rfl⟩
    obtain ⟨m, rfl, hm, hsafe⟩ := contract_at_junction ht hj hsj
    have hsL := hj.elim (subtree_trans (.left (.refl L))) (subtree_trans (.right (.refl L)))
    have hc := expand_cherry_count hm.1 hsafe
    have hi := expand_seed_inventory hm.1 hsafe
    exact ⟨L, m, subtree_nodup hsL ht.1.1, subtree_noCrossProducts hsL ht.2,
      hL, hm, hsafe, by omega, hi ▸ hkeep, hi ▸ he, (expand_minor_cost p L hm.1).symm⟩
  · rintro ⟨L, m, hn, hl, hL, hm, hsafe, hk, hkeep, _, rfl⟩
    refine ⟨expand (operand L) m, (Contraction.expand_valid_iff (operand_partition hn hl) m).mpr hm,
      ?_, ?_, expand_minor_cost p L hm.1⟩
    · rw [expand_cherry_count hm.1 hsafe, hk, hL]
    · rwa [expand_seed_inventory hm.1 hsafe]

/-! ## Tree preservation and recursion -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Contracting a legal partition in a tree gives a tree. -/
theorem contract_isTree {p : Problem Rel} {ops : I → JoinTree Rel}
    (hT : (queryGraph p).IsTree) (hP : LegalPartition p ops) :
    (queryGraph (contract p ops)).IsTree := by
  classical
  let G := queryGraph p
  have hcover (x : Rel) : ∃ i, x ∈ (ops i).leafSet := by
    have hx : x ∈ expandSupport ops Finset.univ := hP.cover.symm ▸ Finset.mem_univ x
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi⟩
  choose f hf using hcover
  have fiber (x : Rel) (i : I) : f x = i ↔ x ∈ (ops i).leafSet :=
    ⟨fun e => e ▸ hf x, fun hi => by
      by_contra hne
      exact Finset.disjoint_left.mp (hP.disjoint hne) (hf x) hi⟩
  have surj : Function.Surjective f := fun i =>
    let ⟨x, hx⟩ := QueryGraph.leafSet_nonempty (ops i)
    ⟨x, (fiber x i).2 hx⟩
  have map_crossing {i j : I} (hne : i ≠ j)
      (h : HasCrossingEdge p (ops i).leafSet (ops j).leafSet) : (G.map f).Adj i j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hneXY : x ≠ y := fun e => Finset.disjoint_left.mp (hP.disjoint hne) hx (e ▸ hy)
    exact ⟨hne, x, y, ⟨hneXY, hxy⟩, (fiber x i).2 hx, (fiber y j).2 hy⟩
  have hmap : queryGraph (contract p ops) = G.map f := by
    ext i j
    constructor
    · rintro ⟨hne, h | h⟩
      · exact map_crossing hne h
      · exact (map_crossing hne.symm h).symm
    · rintro ⟨hne, x, y, hxy, rfl, rfl⟩
      exact ⟨hne, Or.inl ⟨x, hf x, y, hf y, hxy.2⟩⟩
  rw [hmap]
  -- Project the source walks, ignoring steps that stay in the same fiber.
  have hpre : (G.map f).Preconnected := by
    intro i j
    obtain ⟨x, rfl⟩ := surj i
    obtain ⟨y, rfl⟩ := surj j
    rw [reachable_iff_reflTransGen]
    apply ((reachable_iff_reflTransGen x y).1 (hT.connected x y)).lift' f
    intro a b hab
    change Relation.ReflTransGen (G.map f).Adj (f a) (f b)
    by_cases h : f a = f b
    · rw [h]
    · exact .single (SimpleGraph.map_adj_apply' (G := G) hab h)
  refine isTree_of_minimal_connected ⟨@SimpleGraph.Connected.mk _ _ hpre (hT.connected.nonempty.map f), ?_⟩
  intro H hH hle
  -- Lift H by retaining every internal edge and exactly the edges that project into H.
  let K : SimpleGraph Rel := {
    Adj := fun x y => G.Adj x y ∧ (f x = f y ∨ H.Adj (f x) (f y))
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hinside {a b} (he : f a = f b) : K.Reachable a b := by
    let U := (ops (f a)).leafSet
    let φ : (G.induce (↑U : Set Rel)) →g K := {
      toFun := Subtype.val
      map_rel' := fun {x y} hxy => ⟨hxy, Or.inl (((fiber x _).2 x.2).trans ((fiber y _).2 y.2).symm)⟩ }
    have hconn := connected_support (hP.nodup (f a)) (hP.noCross (f a))
    exact (hconn ⟨a, hf a⟩ ⟨b, he.symm ▸ hf b⟩).map φ
  have hlift {i j} (h : H.Reachable i j) :
      ∀ x y, f x = i → f y = j → K.Reachable x y := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun x y hx hy => hinside (hx.trans hy.symm)
    | @tail j k _ hjk ih =>
        intro x y hx hy
        obtain ⟨_, a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj' _ _ _ _).mp (hle hjk)
        have habK : K.Adj a b := ⟨hab, Or.inr (ha.symm ▸ hb.symm ▸ hjk)⟩
        exact (ih x a hx ha).trans (habK.reachable.trans (hinside (hb.trans hy.symm)))
  have hK : K.Connected := @SimpleGraph.Connected.mk _ _
    (fun x y => hlift (hH (f x) (f y)) x y rfl rfl) hT.connected.nonempty
  have hGK : G ≤ K := (isTree_iff_minimal_connected.mp hT).le_of_le hK (fun _ _ h => h.1)
  refine (SimpleGraph.map_monotone f hGK).trans ?_
  intro i j hij
  obtain ⟨hne, a, b, ⟨_, h | h⟩, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hij
  · exact (hne h).elim
  · exact h

/-- The legal one-wing minor of a query tree is again a tree. -/
theorem wingMinor_isTree {p : Problem Rel} {L : JoinTree Rel}
    (hT : (queryGraph p).IsTree) (hn : L.leaves.Nodup) (hc : NoCrossProducts p L) :
    (queryGraph (contract p (operand L))).IsTree :=
  contract_isTree hT (operand_partition hn hc)

/-- Fast path for a fixed operand: if an unrestricted minor optimizer already
    avoids a synthetic cherry and has the requested count, it is optimal even
    against *all* source plans retaining that operand. Without these checks an
    unrestricted optimizer need not solve the prescribed cherry class. -/
theorem unrestricted_minor_hits_class {p : Problem Rel} {L : JoinTree Rel}
    (hn : L.leaves.Nodup) (hc : NoCrossProducts p L) (hsingle : (cherries L).length = 1)
    {m : JoinTree (MinorRel L)} (hm : IsOptimalPlan (contract p (operand L)) m)
    (hs : NoSyntheticCherry m) {k : Nat} (hk : (cherries m).length = k) :
    let t := expand (operand L) m
    IsValidPlan p t ∧ (cherries t).length = k + 1 ∧
      COut p t = COut (contract p (operand L)) m + COut p L ∧
      ∀ s ∈ Set.range (expand (operand L)), IsValidPlan p s → COut p t ≤ COut p s := by
  obtain ⟨hvalid, hmin⟩ := (Contraction.optimal_iff_expanded_min (operand_partition hn hc) m).mp hm
  refine ⟨hvalid, by rw [expand_cherry_count hm.1.1 hs, hk, hsingle], expand_minor_cost p L hm.1.1, ?_⟩
  rintro _ ⟨u, rfl⟩ hu
  exact hmin u hu

/-- A candidate wing test in the original query: it has exactly one seed, lies
    on the indicated side of a genuine boundary edge, and that entire side
    contains no other seed of the requested matching. -/
def PureOperand (p : Problem Rel) (M : Finset (Finset Rel)) (L : JoinTree Rel) : Prop :=
  ∃ e a b, cherries L = [e] ∧ a ∈ L.leafSet ∧ b ∉ L.leafSet ∧ (queryGraph p).Adj a b ∧
    (↑L.leafSet : Set Rel) ⊆ cutSide (queryGraph p) a b ∧
    ∀ f ∈ M, (↑f : Set Rel) ⊆ cutSide (queryGraph p) a b ↔ f = e

private theorem eligible_of_pure {p : Problem Rel} {t : JoinTree Rel} {e : Finset Rel}
    (ht : IsValidPlan p t) (w : Wing p t e) (hw : w.IsPure) :
    PureOperand p (cherries t).toFinset w.operand := by
  have hOut : w.outside ∉ w.operand.leafSet :=
    Finset.disjoint_right.mp (w.maximal.separated ht.1.1) w.outside_mem
  exact ⟨e, w.inside, w.outside, w.maximal.single, w.inside_mem, hOut, w.edge,
    w.operand_subset_cutSide ht, fun f hf => hw f (List.mem_toFinset.mp hf)⟩

/-- All feasible `k+1`-cherry costs, not just a selected optimum, are recovered
    by enumerating pure operands and safe `k`-cherry minor plans. The edge used
    to justify inclusion need not be the first junction of a returned minor optimum. -/
theorem pureWing_costs_eq {p : Problem Rel} (tree : (queryGraph p).IsTree) {k : Nat}
    (hk : 1 ≤ k) (keep : Finset (Finset Rel) → Prop) :
    sourceCosts p (k + 1) keep = minorCosts p k keep (PureOperand p) := by
  apply costs_eq_of_junction_cover
  intro t ht hc _
  have hh : 2 ≤ (cherries t).length := by omega
  obtain ⟨wing, _, _, _, i, _, _, hw, _⟩ := exists_wingFamily_with_two_pure ht tree hh
  let w := wing i
  exact ⟨w.operand, w.sibling, w.maximal.junction, by simp [w.maximal.single], w.maximal.other,
    eligible_of_pure ht w hw⟩

/-- Equality of attained optima, including infeasible cherry classes (neither
    side then has a least element). Costs are root-inclusive exact rationals. -/
theorem pureWing_minimum_iff {p : Problem Rel} (tree : (queryGraph p).IsTree) {k : Nat}
    (hk : 1 ≤ k) (keep : Finset (Finset Rel) → Prop) (z : Rat) :
    IsLeast (sourceCosts p (k + 1) keep) z ↔ IsLeast (minorCosts p k keep (PureOperand p)) z := by
  rw [pureWing_costs_eq tree hk]

end JoinOrder.PureWingSteiner

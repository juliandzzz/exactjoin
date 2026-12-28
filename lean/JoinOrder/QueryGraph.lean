import JoinOrder.Model
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query graph, acyclic edge-splits, cherry matchings, and strict-cap search decisions

Single source of truth unifying the graph, tree-split, cherry-matching, topological
profile, and strict-cap cherry-budget machinery across the entire theory.
-/

open SimpleGraph

namespace JoinOrder.QueryGraph

universe u
variable {Rel : Type u} [Fintype Rel] [DecidableEq Rel]

/-! ## 1. Query graph, edges, and unique-bridge tree splits -/

/-- The loopless undirected query graph with the model's crossing semantics. -/
def queryGraph (p : Problem Rel) : SimpleGraph Rel where
  Adj a b := a ≠ b ∧ CrossAdj p a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- An unordered query edge with both endpoints in `S`. -/
def EdgeWithin (p : Problem Rel) (S e : Finset Rel) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ CrossAdj p a b ∧ e = {a, b}

theorem EdgeWithin.mono {p : Problem Rel} {S T e : Finset Rel}
    (h : EdgeWithin p S e) (hST : S ⊆ T) : EdgeWithin p T e := by
  obtain ⟨a, ha, b, hb, hab, hxy, rfl⟩ := h
  exact ⟨a, hST ha, b, hST hb, hab, hxy, rfl⟩

theorem EdgeWithin.subset {p : Problem Rel} {S e : Finset Rel}
    (h : EdgeWithin p S e) : e ⊆ S := by
  obtain ⟨a, ha, b, hb, _, _, rfl⟩ := h
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ha
  · rwa [Finset.mem_singleton.mp hx]

/-- All loopless unordered edges of `p`, as two-element supports. -/
noncomputable def queryEdges (p : Problem Rel) : Finset (Finset Rel) := by
  classical exact Finset.univ.filter (EdgeWithin p Finset.univ)

theorem mem_queryEdges {p : Problem Rel} {e : Finset Rel} :
    e ∈ queryEdges p ↔ ∃ x y, x ≠ y ∧ CrossAdj p x y ∧ e = {x, y} := by
  classical simp [queryEdges, EdgeWithin]

theorem queryEdges_card {p : Problem Rel} {e : Finset Rel} (he : e ∈ queryEdges p) :
    e.card = 2 := by
  obtain ⟨x, y, hxy, _, rfl⟩ := mem_queryEdges.mp he
  simp [hxy]

/-- Edges from `E` wholly contained in `X`. -/
def edgesIn (E : Finset (Finset Rel)) (X : Finset Rel) : Finset (Finset Rel) :=
  E.filter (fun e => e ⊆ X)

omit [Fintype Rel] in
theorem edgesIn_mono {E : Finset (Finset Rel)} {X Y : Finset Rel} (h : X ⊆ Y) :
    edgesIn E X ⊆ edgesIn E Y := by
  intro e he
  obtain ⟨heE, heX⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heE, heX.trans h⟩

omit [Fintype Rel] in
theorem edgesIn_disjoint {E : Finset (Finset Rel)} {L R : Finset Rel}
    (hcard2 : ∀ e ∈ E, 2 ≤ e.card) (hdisj : Disjoint L R) :
    Disjoint (edgesIn E L) (edgesIn E R) := by
  rw [Finset.disjoint_left]
  intro e heL heR
  simp only [edgesIn, Finset.mem_filter] at heL heR
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < e.card by have := hcard2 e heL.1; omega)
  exact Finset.disjoint_left.mp hdisj (heL.2 hx) (heR.2 hx)

omit [Fintype Rel] in
theorem edgesIn_singleton {E : Finset (Finset Rel)}
    (hcard2 : ∀ e ∈ E, 2 ≤ e.card) (a : Rel) : edgesIn E ({a} : Finset Rel) = ∅ := by
  ext e
  simp only [edgesIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro he hsub
  have hle : e.card ≤ ({a} : Finset Rel).card := Finset.card_le_card hsub
  have h2 := hcard2 e he
  simp only [Finset.card_singleton] at hle
  omega

/-- Unique bridge edge `e ∈ E` connecting disjoint supports `L` and `R`. -/
def Bridge (E : Finset (Finset Rel)) (L R e : Finset Rel) : Prop :=
  e ∈ edgesIn E (L ∪ R) ∧ e ∉ edgesIn E L ∧ e ∉ edgesIn E R ∧
    edgesIn E (L ∪ R) = insert e (edgesIn E L ∪ edgesIn E R)

/-- Every internal join of `t` separates a unique bridge edge in `E`. -/
def TreeEdgeSplit (E : Finset (Finset Rel)) : JoinTree Rel → Prop
  | .leaf _ => True
  | .join l r => (∃ e, Bridge E l.leafSet r.leafSet e) ∧ TreeEdgeSplit E l ∧ TreeEdgeSplit E r

/-- Edge-count certificate of a tree query (`|E| = |V| - 1` covering all adjacencies). -/
structure TreeInventory (p : Problem Rel) (E : Finset (Finset Rel)) : Prop where
  edgeSize : ∀ e ∈ E, 2 ≤ e.card
  coversAdj : ∀ {x y}, x ≠ y → CrossAdj p x y → ({x, y} : Finset Rel) ∈ E
  edgeCount : E.card + 1 = Fintype.card Rel

/-- A split trace lists the bridge edge at each internal join in preorder. -/
def SplitTrace (E : Finset (Finset Rel)) : JoinTree Rel → List (Finset Rel) → Prop
  | .leaf _, es => es = []
  | .join l r, es => ∃ e ls rs, Bridge E l.leafSet r.leafSet e ∧
      SplitTrace E l ls ∧ SplitTrace E r rs ∧ es = e :: (ls ++ rs)

private theorem exists_split_prefix {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {L R : Finset Rel} (hd : Disjoint L R)
    (hc : HasCrossingEdge p L R) :
    ∃ e, e ∈ edgesIn E (L ∪ R) ∧ e ∉ edgesIn E L ∧ e ∉ edgesIn E R ∧
      insert e (edgesIn E L ∪ edgesIn E R) ⊆ edgesIn E (L ∪ R) := by
  obtain ⟨x, hx, y, hy, hadj⟩ := hc
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd (h ▸ hx) hy
  let e : Finset Rel := {x, y}
  have he : e ∈ edgesIn E (L ∪ R) := Finset.mem_filter.mpr ⟨hE.coversAdj hxy hadj,
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ hx, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hy)⟩⟩
  have hnL : e ∉ edgesIn E L := fun h =>
    Finset.disjoint_left.mp hd ((Finset.mem_filter.mp h).2 (by simp [e])) hy
  have hnR : e ∉ edgesIn E R := fun h =>
    Finset.disjoint_left.mp hd hx ((Finset.mem_filter.mp h).2 (by simp [e]))
  exact ⟨e, he, hnL, hnR, Finset.insert_subset_iff.mpr
    ⟨he, Finset.union_subset (edgesIn_mono Finset.subset_union_left)
      (edgesIn_mono Finset.subset_union_right)⟩⟩

private theorem split_prefix_card {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {L R e : Finset Rel} (hLR : Disjoint L R)
    (hnL : e ∉ edgesIn E L) (hnR : e ∉ edgesIn E R) :
    (insert e (edgesIn E L ∪ edgesIn E R)).card =
      (edgesIn E L).card + (edgesIn E R).card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [hnL, hnR]),
    Finset.card_union_of_disjoint (edgesIn_disjoint hE.edgeSize hLR)]

private theorem support_card_le_edges_add_one {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {t : JoinTree Rel} (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    t.leafSet.card ≤ (edgesIn E t.leafSet).card + 1 := by
  induction t with
  | leaf a => simp [edgesIn_singleton hE.edgeSize]
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      obtain ⟨hcross, hl, hr⟩ := hc
      have hLR := children_leafSets_disjoint l r hn
      obtain ⟨e, _, hnL, hnR, hsub⟩ := exists_split_prefix hE hLR hcross
      have hcard := Finset.card_le_card hsub
      rw [split_prefix_card hE hLR hnL hnR] at hcard
      rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hLR]
      have := ihl hnl hl; have := ihr hnr hr; omega

private theorem treeEdgeSplit_of_card_upper {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {t : JoinTree Rel} (hn : t.leaves.Nodup) (hc : NoCrossProducts p t)
    (ht : (edgesIn E t.leafSet).card + 1 ≤ t.leafSet.card) : TreeEdgeSplit E t := by
  induction t with
  | leaf _ => trivial
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      obtain ⟨hcross, hl, hr⟩ := hc
      have hLR := children_leafSets_disjoint l r hn
      obtain ⟨e, he, hnL, hnR, hsub⟩ := exists_split_prefix hE hLR hcross
      have hcard := Finset.card_le_card hsub
      have hprefix := split_prefix_card hE hLR hnL hnR
      rw [hprefix] at hcard
      rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hLR] at ht
      have hlowL := support_card_le_edges_add_one hE hnl hl
      have hlowR := support_card_le_edges_add_one hE hnr hr
      have hexact : edgesIn E (l.leafSet ∪ r.leafSet) = insert e (edgesIn E l.leafSet ∪ edgesIn E r.leafSet) :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hprefix]; omega)).symm
      exact ⟨⟨e, he, hnL, hnR, hexact⟩, ihl hnl hl (by omega), ihr hnr hr (by omega)⟩

/-- On tree edge inventory data, every full valid plan satisfies `TreeEdgeSplit`. -/
theorem treeEdgeSplit_of_inventory {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {t : JoinTree Rel} (ht : IsValidPlan p t) : TreeEdgeSplit E t := by
  apply treeEdgeSplit_of_card_upper hE ht.1.1 ht.2
  simpa [ht.1.2, edgesIn] using hE.edgeCount.le

/-- Every no-cross-product plan with distinct leaves induces a connected query support. -/
theorem connected_support {p : Problem Rel} {t : JoinTree Rel}
    (hn : t.leaves.Nodup) (ht : NoCrossProducts p t) :
    ((queryGraph p).induce (↑t.leafSet : Set Rel)).Connected := by
  induction t with
  | leaf v =>
      refine { preconnected := ?_, nonempty := ⟨⟨v, by simp⟩⟩ }
      intro a b
      have ha : a.val = v := by simpa using a.property
      have hb : b.val = v := by simpa using b.property
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst b; exact Reachable.rfl
  | join l r ihl ihr =>
      obtain ⟨a, ha, b, hb, hab⟩ := ht.1
      have hnab : a ≠ b := fun he => Finset.disjoint_left.mp
        (children_leafSets_disjoint l r hn) ha (he.symm ▸ hb)
      rw [JoinTree.leafSet_join, Finset.coe_union]
      exact connected_induce_union (ihl (List.nodup_append.mp hn).1 ht.2.1).preconnected
        (ihr (List.nodup_append.mp hn).2.1 ht.2.2).preconnected ha hb ⟨hnab, hab⟩

theorem reachable_delete_of_induce_connected {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y u v : V} (hS : (G.induce S).Connected) (hxy : ¬ (x ∈ S ∧ y ∈ S))
    (hu : u ∈ S) (hv : v ∈ S) : (G.deleteEdges {s(x, y)}).Reachable u v := by
  let f : G.induce S →g G.deleteEdges {s(x, y)} :=
    { toFun := Subtype.val
      map_rel' := by
        intro p q hpq
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hpq, ?_⟩
        intro h
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact hxy ⟨hp ▸ p.property, hq ▸ q.property⟩
        · exact hxy ⟨hq ▸ q.property, hp ▸ p.property⟩ }
  exact (hS ⟨u, hu⟩ ⟨v, hv⟩).map f

/-- Acyclic graphs have at most one crossing edge between disjoint connected supports. -/
theorem connected_crossing_unique {V : Type*} {G : SimpleGraph V} {s u : Set V}
    (hG : G.IsAcyclic) (hs : (G.induce s).Connected) (hu : (G.induce u).Connected)
    (hd : Disjoint s u) {a b : V} (ha : a ∈ s) (hb : b ∈ u) (hab : G.Adj a b)
    {x y : V} (hx : x ∈ s) (hy : y ∈ u) (hxy : G.Adj x y) : x = a ∧ y = b := by
  have hax := reachable_delete_of_induce_connected (x := a) (y := b) hs
    (fun h => Set.disjoint_left.mp hd h.2 hb) ha hx
  have hby := reachable_delete_of_induce_connected (x := a) (y := b) hu
    (fun h => Set.disjoint_left.mp hd ha h.1) hb hy
  have he : s(x, y) = s(a, b) := by
    by_contra hn
    have hxy' : (G.deleteEdges {s(a, b)}).Adj x y := by simpa using And.intro hxy hn
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hab)
      (hax.trans (hxy'.reachable.trans hby.symm))
  rcases Sym2.eq_iff.mp he with h | ⟨h, _⟩
  · exact h
  · exact (Set.disjoint_left.mp hd hx (h ▸ hb)).elim

private theorem bridge_of_unique_crossing {p : Problem Rel} {L R : Finset Rel} (hd : Disjoint L R)
    {a b : Rel} (ha : a ∈ L) (hb : b ∈ R) (hab : CrossAdj p a b)
    (uniq : ∀ x ∈ L, ∀ y ∈ R, CrossAdj p x y → x = a ∧ y = b) :
    Bridge (queryEdges p) L R {a, b} := by
  classical
  have haR : a ∉ R := Finset.disjoint_left.mp hd ha
  have hbL : b ∉ L := Finset.disjoint_right.mp hd hb
  have hEdge : {a, b} ∈ queryEdges p := mem_queryEdges.mpr ⟨a, b, fun h => hbL (h ▸ ha), hab, rfl⟩
  have hsub {x y : Rel} {X : Finset Rel} : ({x, y} : Finset Rel) ⊆ X ↔ x ∈ X ∧ y ∈ X := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simp only [Bridge, edgesIn, Finset.mem_filter, hEdge, true_and, hsub, Finset.mem_union, ha, hb,
    haR, hbL, or_true, true_or, true_and, and_false, false_and, not_false_eq_true]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨he, h⟩
    obtain ⟨x, y, _, hxy, rfl⟩ := mem_queryEdges.mp he
    obtain ⟨hx, hy⟩ := hsub.mp h
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Or.inr (Or.inl ⟨he, hsub.mpr ⟨hx, hy⟩⟩)
    · obtain ⟨rfl, rfl⟩ := uniq x hx y hy hxy; exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := uniq y hy x hx hxy.symm; exact Or.inl (Finset.pair_comm _ _)
    · exact Or.inr (Or.inr ⟨he, hsub.mpr ⟨hx, hy⟩⟩)
  · rintro (rfl | ⟨he, hl⟩ | ⟨he, hr⟩)
    · exact ⟨hEdge, hsub.mpr ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩⟩
    · exact ⟨he, hl.trans Finset.subset_union_left⟩
    · exact ⟨he, hr.trans Finset.subset_union_right⟩

/-- On an acyclic query graph, every valid subplan satisfies `TreeEdgeSplit (queryEdges p)`. -/
theorem treeEdgeSplit_of_isAcyclic {p : Problem Rel} (hG : (queryGraph p).IsAcyclic)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hc : NoCrossProducts p t) :
    TreeEdgeSplit (queryEdges p) t := by
  induction t with
  | leaf _ => trivial
  | join l r ihl ihr =>
      obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
      obtain ⟨⟨a, ha, b, hb, hab⟩, hcl, hcr⟩ := hc
      have hd := children_leafSets_disjoint l r hn
      have edges (x) (hx : x ∈ l.leafSet) (y) (hy : y ∈ r.leafSet) (hxy : CrossAdj p x y) :
          (queryGraph p).Adj x y := ⟨fun h => Finset.disjoint_left.mp hd hx (h ▸ hy), hxy⟩
      refine ⟨⟨{a, b}, bridge_of_unique_crossing hd ha hb hab ?_⟩, ihl hl hcl, ihr hr hcr⟩
      intro x hx y hy hxy
      exact connected_crossing_unique hG (connected_support hl hcl) (connected_support hr hcr)
        (Finset.disjoint_coe.mpr hd) ha hb (edges _ ha _ hb hab) hx hy (edges _ hx _ hy hxy)

omit [Fintype Rel] in
/-- A split trace contains every support edge once and no additional edges. -/
theorem exists_splitTrace {E : Finset (Finset Rel)} (hE : ∀ e ∈ E, 2 ≤ e.card)
    {t : JoinTree Rel} (hn : t.leaves.Nodup) (hs : TreeEdgeSplit E t) :
    ∃ es, SplitTrace E t es ∧ es.Nodup ∧ es.toFinset = edgesIn E t.leafSet := by
  induction t with
  | leaf a => exact ⟨[], rfl, List.nodup_nil, by simp [edgesIn_singleton hE]⟩
  | join l r ihl ihr =>
      obtain ⟨⟨e, he⟩, hsl, hsr⟩ := hs
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      obtain ⟨ls, hls, hnls, eqL⟩ := ihl hnl hsl
      obtain ⟨rs, hrs, hnrs, eqR⟩ := ihr hnr hsr
      have hdis := edgesIn_disjoint hE (children_leafSets_disjoint l r hn)
      refine ⟨e :: (ls ++ rs), ⟨e, ls, rs, he, hls, hrs, rfl⟩, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_append.mpr ⟨hnls, hnrs, ?_⟩⟩
        · intro hes
          rcases List.mem_append.mp hes with hel | her
          · exact he.2.1 (eqL ▸ List.mem_toFinset.mpr hel)
          · exact he.2.2.1 (eqR ▸ List.mem_toFinset.mpr her)
        · intro x hx y hy hxy; subst y
          exact Finset.disjoint_left.mp hdis (eqL ▸ List.mem_toFinset.mpr hx)
            (eqR ▸ List.mem_toFinset.mpr hy)
      · rw [List.toFinset_cons, List.toFinset_append, eqL, eqR, JoinTree.leafSet_join, he.2.2.2]

/-- In a full valid plan on a tree, the split trace is a permutation of `E`. -/
theorem full_split_inventory {p : Problem Rel} {E : Finset (Finset Rel)}
    (hE : TreeInventory p E) {t : JoinTree Rel} (ht : IsValidPlan p t) :
    ∃ es, SplitTrace E t es ∧ es.Nodup ∧ es.toFinset = E := by
  obtain ⟨es, htr, hn, he⟩ := exists_splitTrace hE.edgeSize ht.1.1 (treeEdgeSplit_of_inventory hE ht)
  exact ⟨es, htr, hn, by simpa [ht.1.2, edgesIn] using he⟩

/-! ## 2. Plan cherries, topological profile, and the cherry-matching lower bound -/

private def rootCherries (l r : JoinTree Rel) : List (Finset Rel) :=
  match l, r with
  | .leaf a, .leaf b => [{a, b}]
  | _, _ => []

/-- Unordered supports of all leaf-leaf joins, with one entry per occurrence. -/
def cherries : JoinTree Rel → List (Finset Rel)
  | .leaf _ => []
  | .join l r => rootCherries l r ++ (cherries l ++ cherries r)

omit [Fintype Rel] in
private theorem rootCherries_nil_or_leaves (l r : JoinTree Rel) :
    rootCherries l r = [] ∨ ∃ a b, l = .leaf a ∧ r = .leaf b := by
  cases l <;> cases r <;> simp [rootCherries]

/-- Compact topological shape of a join tree: singleton flag, cherry count, bushiness. -/
structure Profile where
  singleton : Bool
  cherries : Nat
  bushy : Bool
  deriving DecidableEq

def Profile.leaf : Profile := ⟨true, 0, false⟩

def Profile.join (x y : Profile) : Profile :=
  ⟨false, x.cherries + y.cherries + (if x.singleton && y.singleton then 1 else 0),
    (!x.singleton && !y.singleton) || x.bushy || y.bushy⟩

def Profile.cappedCherries (limit : Nat) (s : Profile) : Nat := min limit s.cherries

theorem Profile.join_comm (x y : Profile) : x.join y = y.join x := by
  cases x; cases y
  rename_i xs xc xb ys yc yb
  cases xs <;> cases ys <;> cases xb <;> cases yb <;> simp [Profile.join, Nat.add_comm]

def profile : JoinTree Rel → Profile
  | .leaf _ => .leaf
  | .join l r => (profile l).join (profile r)

omit [Fintype Rel] in
@[simp] theorem profile_singleton (t : JoinTree Rel) :
    (profile t).singleton = true ↔ ∃ v, t = .leaf v := by
  cases t <;> simp [profile, Profile.leaf, Profile.join]

omit [Fintype Rel] in
@[simp] theorem profile_cherries (t : JoinTree Rel) :
    (profile t).cherries = (cherries t).length := by
  induction t with
  | leaf _ => rfl
  | join l r ihl ihr =>
      simp only [profile, Profile.join, cherries, List.length_append]
      have hroot : (rootCherries l r).length =
          if (profile l).singleton && (profile r).singleton then 1 else 0 := by
        cases l <;> cases r <;> rfl
      rw [hroot, ihl, ihr]; omega

omit [Fintype Rel] in
@[simp] theorem profile_bushy (t : JoinTree Rel) :
    (profile t).bushy = true ↔ IsBushy t := by
  induction t with
  | leaf _ => simp [profile, Profile.leaf, IsBushy]
  | join l r ihl ihr =>
      change ((!(profile l).singleton && !(profile r).singleton) ||
        (profile l).bushy || (profile r).bushy) = true ↔ IsBushy (.join l r)
      rw [Bool.or_eq_true, Bool.or_eq_true, ihl, ihr, or_assoc]
      cases l <;> cases r <;> simp [IsBushy, profile, Profile.leaf, Profile.join]

omit [Fintype Rel] in
@[simp] theorem profile_cappedCherries (limit : Nat) (t : JoinTree Rel) :
    (profile t).cappedCherries limit = min limit (cherries t).length := by
  simp [Profile.cappedCherries]

/-- Number of joins whose two operands are both nonsingletons. -/
def bushyJunctions : JoinTree Rel → Nat
  | .leaf _ => 0
  | .join l r => bushyJunctions l + bushyJunctions r +
      (if !(profile l).singleton && !(profile r).singleton then 1 else 0)

omit [Fintype Rel] in
/-- Euler identity for join trees: cherries equal bushy junctions plus one (for nonleaves). -/
theorem cherries_eq_junctions (t : JoinTree Rel) :
    (profile t).cherries = bushyJunctions t + if (profile t).singleton then 0 else 1 := by
  induction t with
  | leaf _ => rfl
  | join l r ihl ihr =>
      cases l <;> cases r <;>
        simp [profile, Profile.join, Profile.leaf, bushyJunctions] at ihl ihr ⊢ <;> omega

omit [Fintype Rel] in
@[simp] theorem cherries_eq_nil_iff (t : JoinTree Rel) :
    cherries t = [] ↔ ∃ v, t = .leaf v := by
  rw [← List.length_eq_zero_iff, ← profile_cherries, cherries_eq_junctions]
  cases t <;> simp [profile, Profile.leaf, Profile.join, bushyJunctions]

omit [Fintype Rel] in
theorem bushy_iff_two_cherries (t : JoinTree Rel) :
    IsBushy t ↔ 2 ≤ (cherries t).length := by
  induction t with
  | leaf _ => simp [IsBushy, cherries]
  | join l r ihl ihr =>
      have hjoin : ∀ u : JoinTree Rel, (∃ x y, u = .join x y) ↔ 1 ≤ (cherries u).length := by
        intro u; rw [← profile_cherries, cherries_eq_junctions]; cases u <;> simp [profile, Profile.leaf, Profile.join, bushyJunctions]
      rcases rootCherries_nil_or_leaves l r with hroot | ⟨a, b, rfl, rfl⟩
      · simp only [IsBushy, hjoin, ihl, ihr, cherries, hroot, List.nil_append, List.length_append]
        omega
      · simp [IsBushy, cherries, rootCherries]

omit [Fintype Rel] in
theorem cherries_sublist_of_subtree {s t : JoinTree Rel} (hs : Subtree s t) :
    (cherries s).Sublist (cherries t) := by
  induction hs with
  | refl => exact List.Sublist.refl _
  | @left l r _ ih =>
      exact (ih.trans (List.sublist_append_left (cherries l) (cherries r))).trans
        (List.sublist_append_right (rootCherries l r) _)
  | @right l r _ ih =>
      exact (ih.trans (List.sublist_append_right (cherries l) (cherries r))).trans
        (List.sublist_append_right (rootCherries l r) _)

omit [Fintype Rel] in
theorem leafSet_nonempty (t : JoinTree Rel) : t.leafSet.Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp⟩
  | join l _ ih _ => exact ih.mono (by simp)

omit [Fintype Rel] in
theorem leafSet_card_eq_one_iff_leaf {t : JoinTree Rel} (hn : t.leaves.Nodup) :
    t.leafSet.card = 1 ↔ ∃ v, t = .leaf v := by
  cases t with
  | leaf a => simp
  | join l r =>
      have hdisj := children_leafSets_disjoint l r hn
      have hl : 0 < l.leafSet.card := Finset.card_pos.mpr (leafSet_nonempty l)
      have hr : 0 < r.leafSet.card := Finset.card_pos.mpr (leafSet_nonempty r)
      rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hdisj]
      constructor <;> intro h
      · omega
      · obtain ⟨_, hc⟩ := h; cases hc

omit [Fintype Rel] in
theorem cherryLength_join {l r : JoinTree Rel} (hl : l.leaves.Nodup) (hr : r.leaves.Nodup) :
    (cherries (.join l r)).length =
      (cherries l).length + (cherries r).length +
        (if l.leafSet.card = 1 ∧ r.leafSet.card = 1 then 1 else 0) := by
  have h1 : (profile l).singleton = true ↔ l.leafSet.card = 1 :=
    (profile_singleton l).trans (leafSet_card_eq_one_iff_leaf hl).symm
  have h2 : (profile r).singleton = true ↔ r.leafSet.card = 1 :=
    (profile_singleton r).trans (leafSet_card_eq_one_iff_leaf hr).symm
  rw [← profile_cherries, profile, Profile.join, profile_cherries, profile_cherries]
  have hcond : (((profile l).singleton && (profile r).singleton) = true) ↔
      (l.leafSet.card = 1 ∧ r.leafSet.card = 1) := by
    rw [Bool.and_eq_true, h1, h2]
  simp [hcond]
    <;> first | omega | (cases hpl : (profile l).singleton <;> cases hpr : (profile r).singleton <;> simp_all)

private theorem edge_of_leaf_join {p : Problem Rel} {a b : Rel}
    (hnd : (JoinTree.join (.leaf a) (.leaf b)).leaves.Nodup)
    (hnc : NoCrossProducts p (.join (.leaf a) (.leaf b))) :
    EdgeWithin p (JoinTree.join (.leaf a) (.leaf b)).leafSet {a, b} := by
  have hab : a ≠ b := by simpa [List.nodup_cons] using hnd
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc.1
  have hxa : x = a := by simpa using hx
  have hyb : y = b := by simpa using hy
  subst x; subst y
  exact ⟨a, by simp, b, by simp, hab, hxy, rfl⟩

/-- Master cherry-matching theorem: every recorded cherry is a query edge, distinct cherries
    are vertex-disjoint, and `COut` pays at least the sum of their individual charges. -/
theorem cherryMatching {p : Problem Rel} (hcard : ∀ S, 0 ≤ p.card S)
    {t : JoinTree Rel} (hnd : t.leaves.Nodup) (hnc : NoCrossProducts p t) :
    (∀ e ∈ cherries t, EdgeWithin p t.leafSet e) ∧
      (cherries t).Pairwise Disjoint ∧ ((cherries t).map p.card).sum ≤ COut p t := by
  induction t with
  | leaf _ => simp [cherries]
  | join l r ihl ihr =>
      rcases rootCherries_nil_or_leaves l r with hroot | ⟨a, b, rfl, rfl⟩
      · obtain ⟨hEl, hMl, hCl⟩ := ihl (List.nodup_append.mp hnd).1 hnc.2.1
        obtain ⟨hEr, hMr, hCr⟩ := ihr (List.nodup_append.mp hnd).2.1 hnc.2.2
        simp only [cherries, hroot, List.nil_append, JoinTree.leafSet_join]
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact (hEl e he).mono Finset.subset_union_left
          · exact (hEr e he).mono Finset.subset_union_right
        · refine List.pairwise_append.mpr ⟨hMl, hMr, ?_⟩
          intro e he f hf
          exact (children_leafSets_disjoint l r hnd).mono (hEl e he).subset (hEr f hf).subset
        · rw [List.map_append, List.sum_append, COut_join]
          linarith [hcard (l.leafSet ∪ r.leafSet)]
      · have hEdge := edge_of_leaf_join hnd hnc
        simpa [cherries, rootCherries, Finset.singleton_union] using hEdge

/-- On at least three vertices, the root is not a cherry and its charge is additional. -/
theorem root_add_cherryCharge_le {p : Problem Rel} {S : Finset Rel}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    {t : JoinTree Rel} (ht : On p S t) :
    p.card S + ((cherries t).map p.card).sum ≤ COut p t := by
  cases t with
  | leaf a =>
      have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a)
      simp [hS] at hsize
  | join l r =>
      rcases rootCherries_nil_or_leaves l r with hroot | ⟨a, b, rfl, rfl⟩
      · have hCl := (cherryMatching hcard (List.nodup_append.mp ht.2.1).1 ht.2.2.2.1).2.2
        have hCr := (cherryMatching hcard (List.nodup_append.mp ht.2.1).2.1 ht.2.2.2.2).2.2
        have hu : l.leafSet ∪ r.leafSet = S := (JoinTree.leafSet_join l r).symm.trans ht.1
        simp only [COut_join, hu, cherries, hroot, List.nil_append, List.map_append, List.sum_append]
        linarith
      · have hbound := Finset.card_union_le ({a} : Finset Rel) ({b} : Finset Rel)
        have hu : ({a} ∪ {b} : Finset Rel) = S := by simpa using ht.1
        rw [hu, Finset.card_singleton, Finset.card_singleton] at hbound; omega

private theorem sublist_charge_le {p : Problem Rel} (hcard : ∀ X, 0 ≤ p.card X)
    {es fs : List (Finset Rel)} (h : es.Sublist fs) :
    (es.map p.card).sum ≤ (fs.map p.card).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hcard a]
  | cons_cons a _ ih => simpa only [List.map_cons, List.sum_cons] using add_le_add_right ih (p.card a)

/-- A lower bound on every `k`-edge matching transfers to every plan with at least `k` cherries. -/
theorem matching_lower_of_cherryCount {p : Problem Rel} {S : Finset Rel} {k : Nat} {b : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    (hbound : ∀ M : List (Finset Rel), M.length = k → M.Pairwise Disjoint →
      (∀ e ∈ M, EdgeWithin p S e) → b ≤ (M.map p.card).sum)
    {t : JoinTree Rel} (ht : On p S t) (hk : k ≤ (cherries t).length) :
    p.card S + b ≤ COut p t := by
  have hprefix := List.take_sublist k (cherries t)
  obtain ⟨hEdge, hMatch, _⟩ := cherryMatching hcard ht.2.1 ht.2.2
  have htake := hbound _ (by rw [List.length_take, Nat.min_eq_left hk])
    (hMatch.sublist hprefix) (fun e he => ht.1 ▸ hEdge e (hprefix.subset he))
  exact (add_le_add_right (htake.trans (sublist_charge_le hcard hprefix)) _).trans
    (root_add_cherryCharge_le hcard hsize ht)

/-! ### Instant corollaries of `cherryMatching` (replacing ad-hoc 1- and 2-cherry proofs) -/

/-- Every nonleaf valid subtree contains a cherry edge in `S` costing at most `COut p t`. -/
theorem nonleafCherryLower (p : Problem Rel) (S : Finset Rel) (b : Rat)
    (hcard : ∀ X, 0 ≤ p.card X)
    (hpair : ∀ a ∈ S, ∀ c ∈ S, CrossAdj p a c → b ≤ p.card ({a, c} : Finset Rel))
    (t : JoinTree Rel) (hs : t.leafSet ⊆ S) (hn : t.leaves.Nodup) (ht : NoCrossProducts p t)
    (hnonleaf : ∃ l r, t = .join l r) : b ≤ COut p t := by
  obtain ⟨hEdge, _, hSum⟩ := cherryMatching hcard hn ht
  have hne : cherries t ≠ [] := by
    intro h0; obtain ⟨v, hv⟩ := (cherries_eq_nil_iff t).mp h0
    obtain ⟨_, _, h⟩ := hnonleaf; rw [h] at hv; cases hv
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨a, ha, c, hc, _, hadj, rfl⟩ := (hEdge e (by simp [he])).mono hs
  have h1 := sublist_charge_le hcard (List.singleton_sublist.mpr (show {a, c} ∈ cherries t by simp [he]))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  exact (hpair a ha c hc hadj).trans (h1.trans hSum)

/-- Single-cherry root-separated lower bound on supports of size `≥ 3`. -/
theorem cherryLower {p : Problem Rel} {S : Finset Rel} {b : Rat}
    (hsize : 3 ≤ S.card) (hcard : ∀ X, 0 ≤ p.card X)
    (hpair : ∀ a ∈ S, ∀ c ∈ S, CrossAdj p a c → b ≤ p.card ({a, c} : Finset Rel)) :
    Lower p S (p.card S + b) := by
  intro t ht
  have h1 : 1 ≤ (cherries t).length := by
    cases t with
    | leaf a => have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a); simp [hS] at hsize
    | join l r =>
        have : cherries (.join l r) ≠ [] := by intro h; obtain ⟨_, hc⟩ := (cherries_eq_nil_iff _).mp h; cases hc
        exact List.length_pos_iff.mpr this
  exact matching_lower_of_cherryCount hcard hsize (fun M hlen _ hE => by
    cases M with
    | nil => simp at hlen
    | cons e es =>
        cases es with
        | nil =>
            obtain ⟨a, ha, c, hc, _, hadj, rfl⟩ := hE e (by simp)
            simpa using hpair a ha c hc hadj
        | cons _ _ => simp at hlen) ht h1

/-- Heavy-Subtree Singleton Forcing: if `H ⊆ S` has no edge `< B`, then in any valid plan on `S`
    strictly beating `C(S) + B`, every proper subtree inside `H` must be a leaf. -/
theorem heavySubtreeMustBeLeaf {p : Problem Rel} {S H : Finset Rel} {B : Rat}
    (hcard : ∀ X, 0 ≤ p.card X)
    (hheavy : ∀ a ∈ H, ∀ b ∈ H, CrossAdj p a b → B ≤ p.card ({a, b} : Finset Rel))
    {t s : JoinTree Rel} (ht : On p S t) (hcap : COut p t < p.card S + B)
    (hsub : ProperSubtree s t) (hH : s.leafSet ⊆ H) : ∃ v, s = .leaf v := by
  cases hs_eq : s with
  | leaf v => exact ⟨v, rfl⟩
  | join l r =>
      exfalso
      have hst : Subtree (.join l r) t := by
        cases t with
        | leaf _ => cases hsub
        | join tl tr => rcases hsub with h | h; exact .left (hs_eq ▸ h); exact .right (hs_eq ▸ h)
      have hch := nonleafCherryLower p H B hcard hheavy (.join l r) (hs_eq ▸ hH)
        (subtree_nodup hst ht.2.1) (subtree_noCrossProducts hst ht.2.2) ⟨l, r, rfl⟩
      have hle := properSubtree_cost_add_root_le hcard (hs_eq ▸ hsub)
      rw [ht.1] at hle; linarith

/-- Every bushy plan on `|S| ≥ 3` pays at least `C(S) + d₂` for any 2-matching bound `d₂`. -/
theorem singleCherryLinearity {p : Problem Rel} {S : Finset Rel} {d₂ : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    (hd₂ : ∀ e₁ e₂ : Finset Rel, EdgeWithin p S e₁ → EdgeWithin p S e₂ →
      Disjoint e₁ e₂ → d₂ ≤ p.card e₁ + p.card e₂)
    {t : JoinTree Rel} (ht : On p S t) (hbushy : IsBushy t) :
    p.card S + d₂ ≤ COut p t := by
  apply matching_lower_of_cherryCount hcard hsize (k := 2) _ ht ((bushy_iff_two_cherries t).mp hbushy)
  intro M hlen hPair hE
  rcases M with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩ <;> simp at hlen
  have hdisj : Disjoint e₁ e₂ := (List.pairwise_cons.mp hPair).1 e₂ (by simp)
  simpa [add_zero] using hd₂ e₁ e₂ (hE e₁ (by simp)) (hE e₂ (by simp)) hdisj

/-! ## 3. Strict-cap active cherries, affordable matchings, and search decisions -/

/-- Graph edges whose individual charge fits strictly under `cap` along with the root. -/
def activeEdges (p : Problem Rel) [DecidableRel p.Adj] (S : Finset Rel) (cap : Rat) :
    Finset (Finset Rel) :=
  ((S.offDiag.filter (fun ab => p.Adj ab.1 ab.2 ∨ p.Adj ab.2 ab.1)).image
    (fun ab => ({ab.1, ab.2} : Finset Rel))).filter (fun e => p.card S + p.card e < cap)

@[simp] theorem mem_activeEdges {p : Problem Rel} [DecidableRel p.Adj]
    {S e : Finset Rel} {cap : Rat} :
    e ∈ activeEdges p S cap ↔ EdgeWithin p S e ∧ p.card S + p.card e < cap := by
  simp only [activeEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
  refine and_congr_left (fun _ => ?_)
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hab⟩, hadj⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, hadj, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, hadj, rfl⟩; exact ⟨(a, b), ⟨⟨ha, hb, hab⟩, hadj⟩, rfl⟩

/-- Vertex-disjoint active edge pairs whose combined charge fits strictly under `cap`. -/
def affordablePairs (p : Problem Rel) [DecidableRel p.Adj] (S : Finset Rel) (cap : Rat) :
    Finset (Finset Rel × Finset Rel) :=
  let E := activeEdges p S cap
  (E.product E).filter fun ef => Disjoint ef.1 ef.2 ∧ p.card S + p.card ef.1 + p.card ef.2 < cap

@[simp] theorem mem_affordablePairs {p : Problem Rel} [DecidableRel p.Adj]
    {S e f : Finset Rel} {cap : Rat} :
    (e, f) ∈ affordablePairs p S cap ↔
      (e ∈ activeEdges p S cap ∧ f ∈ activeEdges p S cap) ∧
        Disjoint e f ∧ p.card S + p.card e + p.card f < cap :=
  Finset.mem_filter.trans (and_congr_left fun _ => Finset.mem_product)

/-- Disjoint active edges whose combined charge plus the non-cherry root fits under `cap`. -/
def AffordableMatching (p : Problem Rel) [DecidableRel p.Adj]
    (S : Finset Rel) (cap : Rat) (M : List (Finset Rel)) : Prop :=
  M.Pairwise Disjoint ∧ (∀ e ∈ M, e ∈ activeEdges p S cap) ∧
    p.card S + (M.map p.card).sum < cap

theorem cherries_active {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) :
    ∀ e ∈ cherries t, e ∈ activeEdges p S cap := by
  intro e he
  have hEdge := (cherryMatching hcard ht.2.1 ht.2.2).1 e he
  rw [ht.1] at hEdge
  have hle := sublist_charge_le hcard (List.singleton_sublist.mpr he)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle
  exact mem_activeEdges.mpr ⟨hEdge, by linarith [root_add_cherryCharge_le hcard hsize ht]⟩

theorem exists_affordableMatching_of_cherryCount
    {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat} {j : Nat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap)
    (hj : j ≤ (cherries t).length) :
    ∃ M : List (Finset Rel), M.length = j ∧ AffordableMatching p S cap M := by
  let M := (cherries t).take j
  have hsub := List.take_sublist j (cherries t)
  refine ⟨M, by simp [M, Nat.min_eq_left hj],
    (cherryMatching hcard ht.2.1 ht.2.2).2.1.sublist hsub,
    fun e he => cherries_active hcard hsize ht hcap e (hsub.subset he), ?_⟩
  have hle := sublist_charge_le hcard hsub
  linarith [root_add_cherryCharge_le hcard hsize ht]

theorem cherryCount_le_of_no_affordableMatching
    {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat} {k : Nat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    (hno : ¬ ∃ M : List (Finset Rel), M.length = k + 1 ∧ AffordableMatching p S cap M)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) :
    (cherries t).length ≤ k := by
  by_contra! hgt
  exact hno (exists_affordableMatching_of_cherryCount hcard hsize ht hcap hgt)

theorem bushy_cherryCount_eq_two_of_no_affordableTriple
    {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    (hno : ¬ ∃ M : List (Finset Rel), M.length = 3 ∧ AffordableMatching p S cap M)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) (hb : IsBushy t) :
    (cherries t).length = 2 :=
  le_antisymm (cherryCount_le_of_no_affordableMatching (k := 2) hcard hsize hno ht hcap)
    ((bushy_iff_two_cherries t).mp hb)

theorem subtree_has_activeCherry {p : Problem Rel} [DecidableRel p.Adj]
    {S : Finset Rel} {cap : Rat} (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    {s t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap)
    (hs : Subtree s t) (hn : ∃ l r, s = .join l r) :
    ∃ e ∈ cherries s, e ∈ activeEdges p S cap ∧ e ⊆ s.leafSet := by
  have hne : cherries s ≠ [] := by
    intro hnil; obtain ⟨a, ha⟩ := (cherries_eq_nil_iff s).mp hnil
    obtain ⟨_, _, hr⟩ := hn; rw [hr] at ha; cases ha
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  have hem : e ∈ cherries s := by simp [he]
  have hEdge := (cherryMatching hcard (subtree_nodup hs ht.2.1)
    (subtree_noCrossProducts hs ht.2.2)).1 e hem
  exact ⟨e, hem, cherries_active hcard hsize ht hcap e
    ((cherries_sublist_of_subtree hs).subset hem), hEdge.subset⟩

theorem bushy_has_affordablePair {p : Problem Rel} [DecidableRel p.Adj]
    {S : Finset Rel} {cap : Rat} (hcard : ∀ X, 0 ≤ p.card X) (hsize : 3 ≤ S.card)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) (hb : IsBushy t) :
    (affordablePairs p S cap).Nonempty := by
  obtain ⟨M, hlen, hPair, hAct, hSum⟩ := exists_affordableMatching_of_cherryCount
    hcard hsize ht hcap ((bushy_iff_two_cherries t).mp hb)
  rcases M with _ | ⟨e, _ | ⟨f, _ | _⟩⟩ <;> simp at hlen
  have hDisj : Disjoint e f := (List.pairwise_cons.mp hPair).1 f (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hSum
  exact ⟨(e, f), mem_affordablePairs.mpr ⟨⟨hAct e (by simp), hAct f (by simp)⟩, hDisj, by linarith⟩⟩

inductive Decision where
  | prune
  | linearOnly
  | general
  deriving DecidableEq, Repr

def decideSearch (p : Problem Rel) [DecidableRel p.Adj] (S : Finset Rel) (cap : Rat) : Decision :=
  if 3 ≤ S.card then
    if (activeEdges p S cap).Nonempty then
      if (affordablePairs p S cap).Nonempty then .general else .linearOnly
    else .prune
  else .general

def Allowed (p : Problem Rel) [DecidableRel p.Adj] (S : Finset Rel) (cap : Rat) (t : JoinTree Rel) : Prop :=
  (3 ≤ S.card → ∀ e ∈ cherries t, e ∈ activeEdges p S cap) ∧
    match decideSearch p S cap with
    | .prune => False
    | .linearOnly => ¬ IsBushy t
    | .general => True

theorem decideSearch_sound {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) :
    Allowed p S cap t := by
  by_cases hsize : 3 ≤ S.card
  · have hActive := cherries_active hcard hsize ht hcap
    have hne : cherries t ≠ [] := by
      intro hnil; obtain ⟨a, rfl⟩ := (cherries_eq_nil_iff t).mp hnil
      have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a); simp [hS] at hsize
    obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
    have hNonempty : (activeEdges p S cap).Nonempty := ⟨e, hActive e (by simp [he])⟩
    refine ⟨fun _ => hActive, ?_⟩
    simp only [decideSearch, ite_eq_left hsize, ite_eq_left hNonempty]
    split_ifs with hPair
    · trivial
    · exact fun hb => hPair (bushy_has_affordablePair hcard hsize ht hcap hb)
  · exact ⟨fun h => False.elim (hsize h), by simp [decideSearch, hsize]⟩

theorem prune_lower {p : Problem Rel} [DecidableRel p.Adj] {S : Finset Rel} {cap : Rat}
    (hcard : ∀ X, 0 ≤ p.card X) (hprune : decideSearch p S cap = .prune) : Lower p S cap := by
  intro t ht; by_contra! hcap
  have hAllowed := (decideSearch_sound hcard ht hcap).2
  rwa [hprune] at hAllowed

theorem linearOnly_unique_active {p : Problem Rel} [DecidableRel p.Adj]
    {S : Finset Rel} {cap : Rat} (hcard : ∀ X, 0 ≤ p.card X)
    (hlinear : decideSearch p S cap = .linearOnly)
    {t : JoinTree Rel} (ht : On p S t) (hcap : COut p t < cap) :
    ∃ e ∈ activeEdges p S cap, cherries t = [e] := by
  have hsize : 3 ≤ S.card := by by_contra hn; simp [decideSearch, hn] at hlinear
  obtain ⟨hActive, hLinear⟩ := decideSearch_sound hcard ht hcap
  rw [hlinear] at hLinear
  have hCount : ¬ 2 ≤ (cherries t).length := fun h => hLinear ((bushy_iff_two_cherries t).mpr h)
  cases he : cherries t with
  | nil =>
      obtain ⟨a, rfl⟩ := (cherries_eq_nil_iff t).mp he
      have hS : S = {a} := ht.1.symm.trans (JoinTree.leafSet_leaf a); simp [hS] at hsize
  | cons e es =>
      cases es with
      | nil => exact ⟨e, hActive hsize e (by simp [he]), rfl⟩
      | cons f fs => simp [he] at hCount

/-- Glue valid child plans across a legal cut. -/
theorem glue {p : Problem Rel} {S L R : Finset Rel} (hc : Legal p S L R)
    {l r : JoinTree Rel} (hl : On p L l) (hr : On p R r) : On p S (.join l r) := by
  refine ⟨by simpa only [JoinTree.leafSet_join, hl.1, hr.1] using hc.1, ?_,
    ⟨by simpa only [hl.1, hr.1] using hc.2.2.1, hl.2.2, hr.2.2⟩⟩
  rw [JoinTree.leaves_join, List.nodup_append]
  refine ⟨hl.2.1, hr.2.1, fun a ha b hb hab => ?_⟩
  subst b
  exact Finset.disjoint_left.mp hc.2.1
    (by simpa only [← hl.1, JoinTree.leafSet, List.mem_toFinset] using ha)
    (by simpa only [← hr.1, JoinTree.leafSet, List.mem_toFinset] using hb)

private theorem swap_join_on {p : Problem Rel} {S : Finset Rel} {l r : JoinTree Rel}
    (ht : On p S (.join l r)) : On p S (.join r l) := by
  obtain ⟨hl, hr, hu, hd, ⟨a, ha, b, hb, hab⟩, hle, hre⟩ := joinChildren ht
  exact glue ⟨(Finset.union_comm _ _).trans hu, hd.symm, ⟨b, hb, a, ha, hab.symm⟩, hre, hle⟩ hr hl

private theorem append_seedSpine {p : Problem Rel} {S e : Finset Rel} {l : JoinTree Rel} {v : Rel}
    (ht : On p S (.join l (.leaf v)))
    (hseed : ∃ a b xs, e = {a, b} ∧ On p l.leafSet (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) ∧
        COut p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) = COut p l) :
    ∃ a b xs, e = {a, b} ∧ On p S (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) ∧
      COut p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) = COut p (.join l (.leaf v)) := by
  obtain ⟨a, b, xs, he, hOn, hCost⟩ := hseed
  refine ⟨a, b, xs ++ [v], he, ?_⟩
  rw [JoinTree.caterpillar_append, JoinTree.caterpillar_cons, JoinTree.caterpillar_nil]
  refine ⟨glue (joinChildren ht).2.2 hOn ⟨rfl, List.nodup_singleton v, trivial⟩, ?_⟩
  rw [COut_join, COut_join, hOn.1, hCost]

/-- Every single-cherry valid plan can be reoriented as a left-deep caterpillar with equal cost. -/
theorem uniqueCherry_caterpillar {p : Problem Rel} {S e : Finset Rel} {t : JoinTree Rel}
    (ht : On p S t) (hCherry : cherries t = [e]) :
    ∃ a b xs, e = {a, b} ∧ On p S (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) ∧
      COut p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) = COut p t := by
  induction t generalizing S with
  | leaf _ => simp [cherries] at hCherry
  | join l r ihl ihr =>
      obtain ⟨hl, hr, _⟩ := joinChildren ht
      cases l with
      | leaf a =>
          cases r with
          | leaf b => exact ⟨a, b, [], by simpa [cherries, rootCherries, eq_comm] using hCherry, ht, rfl⟩
          | join x y =>
              obtain ⟨u, v, xs, he, hOn, hCost⟩ := append_seedSpine (swap_join_on ht)
                (ihr hr (by simpa [cherries, rootCherries] using hCherry))
              refine ⟨u, v, xs, he, hOn, hCost.trans ?_⟩
              simp only [COut_join, Finset.union_comm (JoinTree.join x y).leafSet]; ring
      | join x y =>
          cases r with
          | leaf v =>
              exact append_seedSpine ht (ihl hl (by simpa [cherries, rootCherries] using hCherry))
          | join z w =>
              have hn := (bushy_iff_two_cherries (.join (.join x y) (.join z w))).mp
                (Or.inl ⟨⟨x, y, rfl⟩, ⟨z, w, rfl⟩⟩)
              simp [hCherry] at hn

theorem linearSeedOptimal {p : Problem Rel} [DecidableRel p.Adj] {t : JoinTree Rel}
    (ht : IsValidPlan p t) (hcard : ∀ X, 0 ≤ p.card X)
    (hlinear : decideSearch p Finset.univ (COut p t) = .linearOnly)
    (hseed : ∀ e ∈ activeEdges p Finset.univ (COut p t), ∀ u,
      IsValidPlan p u → cherries u = [e] → COut p t ≤ COut p u) : IsOptimalPlan p t := by
  refine ⟨ht, fun u hu => ?_⟩
  by_contra! hcap
  obtain ⟨e, he, hCherry⟩ := linearOnly_unique_active hcard hlinear (on_univ_iff_valid.mpr hu) hcap
  exact (not_le_of_gt hcap) (hseed e he u hu hCherry)

theorem caterpillarSeedOptimal {p : Problem Rel} [DecidableRel p.Adj] {t : JoinTree Rel}
    (ht : IsValidPlan p t) (hcard : ∀ X, 0 ≤ p.card X)
    (hlinear : decideSearch p Finset.univ (COut p t) = .linearOnly)
    (hseed : ∀ a b, ({a, b} : Finset Rel) ∈ activeEdges p Finset.univ (COut p t) →
      ∀ xs, IsValidPlan p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs) →
      COut p t ≤ COut p (JoinTree.caterpillar (.join (.leaf a) (.leaf b)) xs)) :
    IsOptimalPlan p t := by
  apply linearSeedOptimal ht hcard hlinear
  intro e he u hu hCherry
  obtain ⟨a, b, xs, heq, hOn, hCost⟩ := uniqueCherry_caterpillar (on_univ_iff_valid.mpr hu) hCherry
  exact (hseed a b (heq ▸ he) xs (on_univ_iff_valid.mp hOn)).trans_eq hCost

private def fourCycle : Problem (Fin 4) where
  Adj a b := (a.val + 1) % 4 = b.val
  card S := if S.card = 2 then 2 else 1

local instance : DecidableRel fourCycle.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 4 = b.val))

example : decideSearch fourCycle ({0, 1} : Finset (Fin 4)) 3 = .general := by decide +kernel
example : decideSearch fourCycle Finset.univ 3 = .prune := by decide +kernel
example : decideSearch fourCycle Finset.univ 5 = .linearOnly := by decide +kernel
example : decideSearch fourCycle Finset.univ 6 = .general := by decide +kernel

end JoinOrder.QueryGraph

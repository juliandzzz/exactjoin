import JoinOrderNext.TTNClosed

/-!
# Trimming to the Steiner tree of the output vertices

Use the cut characterization: a tree edge belongs to the output hull iff
neither component cut off by it is closed. `Saturated` means never separating
a closed side from its anchor. `Trimming` is an actual two-stage program:
all leaf-only bags are computed first; only Steiner edges can remain, and
the collapsed bags expose precisely their anchor vertices.
-/

namespace JoinOrder.TTN.Network

open Finset JoinTree

variable {V : Type} [DecidableEq V] {G : Network V} {A B X Y S : Finset V}
  {e : V × V} {a b t : JoinTree V}

/-- The entire closed side of a cut, not just a closed subplan. -/
def Limb (G : Network V) (X Y : Finset V) (e : V × V) : Prop :=
  Y ⊆ X ∧ G.Closed Y ∧ G.boundary Y = {e}

def CoreEdge (G : Network V) (X : Finset V) (e : V × V) : Prop :=
  e ∈ G.edges ∧ ¬ ∃ Y, G.Limb X Y e

def envelope (Y : Finset V) (e : V × V) : Finset V := insert e.1 (insert e.2 Y)

/-- Closed limbs always travel together with both ends of their attaching edge. -/
def Saturated (G : Network V) (X S : Finset V) : Prop :=
  ∀ Y e, G.Limb X Y e → envelope Y e ⊆ S ∨ Disjoint (envelope Y e) S

theorem Limb.edge (h : G.Limb X Y e) : e ∈ G.edges :=
  (mem_filter.mp (show e ∈ G.boundary Y by rw [h.2.2]; simp)).1

theorem Limb.touches (h : G.Limb X Y e) : e.1 ∈ Y ∨ e.2 ∈ Y := by
  have he : e ∈ G.boundary Y := by rw [h.2.2]; simp
  exact (mem_filter.mp he).2.imp And.left And.left

theorem Tree.saturated (ht : G.Tree X) : G.Saturated X X := by
  intro Y e h
  have hm := ht.1 e h.edge
  left
  exact insert_subset hm.1 (insert_subset hm.2.1 h.1)

/-- A connected plan inside a cut cannot straddle it without using its edge. -/
private theorem dichotomy (hv : G.Valid t)
    (he : ∀ e ∈ G.boundary Y, ¬ (e.1 ∈ t.leafSet ∧ e.2 ∈ t.leafSet)) :
    t.leafSet ⊆ Y ∨ Disjoint t.leafSet Y := by
  induction t with
  | leaf v =>
    by_cases hm : v ∈ Y <;> simp [hm]
  | join a b ia ib =>
    obtain ⟨ha, hb, hd, hc⟩ := hv
    rw [leafSet_join] at he ⊢
    obtain ⟨f, hf⟩ := card_eq_one.mp hc
    have hm : f ∈ G.cross a.leafSet b.leafSet := by simp [hf]
    obtain ⟨hfe, hfem⟩ := mem_filter.mp hm
    have hnf : f ∉ G.boundary Y := by
      intro hfy
      have hf := he f hfy
      simp only [mem_union] at hf
      tauto
    have hfne := (show ¬ ((f.1 ∈ Y ∧ f.2 ∉ Y) ∨ (f.2 ∈ Y ∧ f.1 ∉ Y)) from
      fun hx => hnf (mem_filter.mpr ⟨hfe, hx⟩))
    have hl := ia ha (fun e he' h => he e he' ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩)
    have hr := ib hb (fun e he' h => he e he' ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩)
    rw [union_subset_iff, disjoint_union_left]
    simp only [Finset.disjoint_left, Finset.subset_iff] at hl hr ⊢
    grind

/-- At a non-fold, a child meeting a saturated closed limb must contain its
attaching edge. Otherwise all of the child is in the limb and its only
boundary is its interface to its sibling, which would make it a fold. -/
private theorem contains_bridge (hv : G.Valid a) (hn : G.Nonunit)
    (hd : Disjoint a.leafSet B) (hf : G.size a.leafSet ≠ G.price a.leafSet B)
    (hl : G.Limb X Y e) (hs : envelope Y e ⊆ a.leafSet ∪ B)
    (hm : ¬ Disjoint a.leafSet Y) : e.1 ∈ a.leafSet ∧ e.2 ∈ a.leafSet := by
  by_contra he
  have hy := (dichotomy (Y := Y) hv (by simpa [hl.2.2] using he)).resolve_right hm
  apply hf
  apply (G.fold_iff hn hd).mpr
  refine ⟨fun v hv => hl.2.1 v (hy hv), subset_antisymm ?_ (cross_boundary hd)⟩
  intro f h
  obtain ⟨hfe, hfa⟩ := mem_filter.mp h
  apply mem_filter.mpr
  refine ⟨hfe, ?_⟩
  have hfeq : (f.1 ∈ Y ∧ f.2 ∉ Y) ∨ (f.2 ∈ Y ∧ f.1 ∉ Y) → f = e := by
    intro z
    have hmem : f ∈ G.boundary Y := mem_filter.mpr ⟨hfe, z⟩
    rwa [hl.2.2, mem_singleton] at hmem
  have he₁ := hs (show e.1 ∈ envelope Y e by simp [envelope])
  have he₂ := hs (show e.2 ∈ envelope Y e by simp [envelope])
  have hys : Y ⊆ a.leafSet ∪ B := (show Y ⊆ envelope Y e by intro v hv; simp [envelope, hv]).trans hs
  simp only [mem_union, Finset.subset_iff] at hy hys he₁ he₂
  grind

theorem Saturated.split (hs : G.Saturated X (a.leafSet ∪ b.leafSet)) (hn : G.Nonunit)
    (hv : G.Valid (join a b)) (hf : ¬ G.IsFold a.leafSet b.leafSet) :
    G.Saturated X a.leafSet ∧ G.Saturated X b.leafSet := by
  obtain ⟨ha, hb, hd, _⟩ := hv

  have both (Y e) (hl : G.Limb X Y e) :
      envelope Y e ⊆ a.leafSet ∨ envelope Y e ⊆ b.leafSet ∨
        Disjoint (envelope Y e) (a.leafSet ∪ b.leafSet) := by
    rcases hs Y e hl with h | h
    · have h₁ := contains_bridge ha hn hd (fun h => hf (.inl h)) hl h
      rw [union_comm] at h
      have h₂ := contains_bridge hb hn hd.symm (by rw [G.price_comm]; exact fun h => hf (.inr h)) hl h
      have he := hl.touches
      simp only [envelope, Finset.subset_iff, mem_union, disjoint_left]
        at h h₁ h₂ hd ⊢
      grind
    · exact .inr (.inr h)
  constructor
  · intro Y e hl
    rcases both Y e hl with h | h | h
    · exact .inl h
    · exact .inr (Disjoint.mono_left h hd.symm)
    · exact .inr (disjoint_union_right.mp h).1
  · intro Y e hl
    rcases both Y e hl with h | h | h
    · exact .inr (Disjoint.mono_left h hd)
    · exact .inl h
    · exact .inr (disjoint_union_right.mp h).2

open scoped Classical

/-- The genuine subnetwork on the output hull, retaining the original opens. -/
noncomputable def core (G : Network V) (X : Finset V) : Network V :=
  { G with edges := G.edges.filter fun e => G.CoreEdge X e }

/-- Restriction to output vertices and endpoints of surviving edges. -/
noncomputable def retain (G : Network V) (X S : Finset V) : Finset V :=
  S.filter fun v => G.leg v ≠ 1 ∨ ∃ e ∈ (G.core X).edges, e.1 = v ∨ e.2 = v

theorem mem_retain {v : V} : v ∈ G.retain X S ↔
    v ∈ S ∧ (G.leg v ≠ 1 ∨ ∃ e ∈ (G.core X).edges, e.1 = v ∨ e.2 = v) := mem_filter

theorem retain_sub (G : Network V) (X S : Finset V) : G.retain X S ⊆ S := filter_subset _ _

theorem retain_union (G : Network V) (X A B : Finset V) :
    G.retain X (A ∪ B) = G.retain X A ∪ G.retain X B := filter_union _ _ _

theorem Saturated.core_boundary (hs : G.Saturated X S) (he : e ∈ G.boundary S) :
    e ∈ (G.core X).edges := by
  obtain ⟨he, hside⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he, he, ?_⟩
  rintro ⟨Y, hl⟩
  have h₁ : e.1 ∈ envelope Y e := by simp [envelope]
  have h₂ : e.2 ∈ envelope Y e := by simp [envelope]
  rcases hs Y e hl with h | h
  · have := h h₁
    have := h h₂
    tauto
  · exact hside.elim (fun h' => disjoint_left.mp h h₁ h'.1) (fun h' => disjoint_left.mp h h₂ h'.1)

theorem endpoints (he : e ∈ (G.core X).edges) (S : Finset V) :
    (e.1 ∈ G.retain X S ↔ e.1 ∈ S) ∧ (e.2 ∈ G.retain X S ↔ e.2 ∈ S) :=
  ⟨⟨fun h => G.retain_sub _ _ h, fun h => mem_retain.mpr ⟨h, .inr ⟨e, he, .inl rfl⟩⟩⟩,
   ⟨fun h => G.retain_sub _ _ h, fun h => mem_retain.mpr ⟨h, .inr ⟨e, he, .inr rfl⟩⟩⟩⟩

theorem Saturated.boundary (hs : G.Saturated X S) :
    (G.core X).boundary (G.retain X S) = G.boundary S := by
  ext e
  constructor
  · intro hm
    obtain ⟨he, h⟩ := mem_filter.mp hm
    rw [(endpoints he S).1, (endpoints he S).2] at h
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, h⟩
  · intro hm
    have he := hs.core_boundary hm
    apply mem_filter.mpr
    rw [(endpoints he S).1, (endpoints he S).2]
    exact ⟨he, (mem_filter.mp hm).2⟩

theorem Saturated.size (hs : G.Saturated X S) :
    (G.core X).size (G.retain X S) = G.size S := by
  rw [Network.size, Network.size, hs.boundary]
  have hp : (∏ v ∈ G.retain X S, G.leg v) = ∏ v ∈ S, G.leg v := by
    apply prod_subset (G.retain_sub X S)
    intro v hv h
    exact Classical.byContradiction fun hn => h (mem_retain.mpr ⟨hv, .inl hn⟩)
  exact congrArg (· * ∏ e ∈ G.boundary S, G.dim e) hp

theorem Saturated.cross (hs : G.Saturated X A) (hd : Disjoint A B) :
    (G.core X).cross (G.retain X A) (G.retain X B) = G.cross A B := by
  ext e
  constructor
  · intro hm
    obtain ⟨he, h⟩ := mem_filter.mp hm
    rw [(endpoints he A).1, (endpoints he A).2, (endpoints he B).1, (endpoints he B).2] at h
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, h⟩
  · intro hm
    have he := hs.core_boundary (cross_boundary hd hm)
    apply mem_filter.mpr
    rw [(endpoints he A).1, (endpoints he A).2, (endpoints he B).1, (endpoints he B).2]
    exact ⟨he, (mem_filter.mp hm).2⟩

theorem Saturated.union (ha : G.Saturated X A) (hb : G.Saturated X B) :
    G.Saturated X (A ∪ B) := by
  intro Y e hl
  rcases ha Y e hl with h | h
  · exact .inl (h.trans subset_union_left)
  rcases hb Y e hl with h' | h'
  · exact .inl (h'.trans subset_union_right)
  exact .inr (disjoint_union_right.mpr ⟨h, h'⟩)

theorem Saturated.inter (ha : G.Saturated X A) (hb : G.Saturated X B) :
    G.Saturated X (A ∩ B) := by
  intro Y e hl
  rcases ha Y e hl with h | h
  · rcases hb Y e hl with h' | h'
    · exact .inl (subset_inter h h')
    · exact .inr (h'.mono_right inter_subset_right)
  · exact .inr (h.mono_right inter_subset_left)

theorem Saturated.sdiff (ha : G.Saturated X A) (hb : G.Saturated X B) :
    G.Saturated X (A \ B) := by
  intro Y e hl
  rcases ha Y e hl with h | h
  · rcases hb Y e hl with h' | h'
    · exact .inr (disjoint_left.mpr fun _ hm hp => (mem_sdiff.mp hp).2 (h' hm))
    · exact .inl (fun _ hm => mem_sdiff.mpr ⟨h hm, disjoint_left.mp h' hm⟩)
  · exact .inr (h.mono_right sdiff_subset)

/-- A connected saturated support cannot lose every vertex under trimming.
In fact nonemptiness here needs no connectedness of the support. -/
theorem Saturated.nonempty (hs : G.Saturated X S) (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hx : S ⊆ X) (hne : S.Nonempty) :
    (G.retain X S).Nonempty := by
  by_contra hn
  have hem := not_nonempty_iff_eq_empty.mp hn
  have hbd : G.boundary S = ∅ := by rw [← hs.boundary, hem]; simp [Network.boundary]
  obtain ⟨a, ha, he⟩ := ht.2
  have h := dichotomy (Y := S) ha (by simp [hbd])
  rw [he] at h
  rcases h with h | h
  · obtain ⟨v, hv, hl⟩ := ho
    exact hn ⟨v, mem_retain.mpr ⟨h hv, .inl hl.ne'⟩⟩
  · obtain ⟨v, hv⟩ := hne
    exact disjoint_left.mp h (hx hv) hv

theorem Saturated.subset (ha : G.Saturated X A) (hb : G.Saturated X B) (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hx : A ⊆ X) (h : G.retain X A ⊆ G.retain X B) : A ⊆ B := by
  intro v hv
  by_contra hn
  obtain ⟨w, hw⟩ := (ha.sdiff hb).nonempty ht ho (sdiff_subset.trans hx)
    ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩
  obtain ⟨hm, he⟩ := mem_retain.mp hw
  exact (mem_sdiff.mp hm).2 (G.retain_sub _ _ (h (mem_retain.mpr ⟨(mem_sdiff.mp hm).1, he⟩)))

theorem Saturated.disjoint (ha : G.Saturated X A) (hb : G.Saturated X B) (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hx : A ⊆ X) (h : Disjoint (G.retain X A) (G.retain X B)) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨w, hw⟩ := (ha.inter hb).nonempty ht ho (inter_subset_left.trans hx)
    ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩
  obtain ⟨hm, he⟩ := mem_retain.mp hw
  exact disjoint_left.mp h (mem_retain.mpr ⟨(mem_inter.mp hm).1, he⟩)
    (mem_retain.mpr ⟨(mem_inter.mp hm).2, he⟩)

private theorem removed (ht : G.Tree X) (hn : G.Nonunit) (ha : A ⊆ X)
    (hd : Disjoint A B) (hx : (G.cross A B).card = 1) (hf : G.size A = G.price A B)
    (hs : (G.retain X A).card ≤ 1) : G.retain X A = ∅ := by
  obtain ⟨hcl, hbd⟩ := (G.fold_iff hn hd).mp hf
  obtain ⟨e, he⟩ := card_eq_one.mp hx
  have hl : G.Limb X A e := ⟨ha, hcl, hbd.trans he⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hm, ho⟩ := mem_retain.mp hv
  obtain ⟨f, hfg, hvf⟩ := ho.resolve_left (not_not.mpr (hcl v hm))
  obtain ⟨hfe, _, hnlimb⟩ := mem_filter.mp hfg
  have hsep : f ∉ G.boundary A := by
    rw [hbd, he, mem_singleton]
    exact fun h => hnlimb ⟨A, h ▸ hl⟩
  have hne := (ht.1 f hfe).2.2
  have hfem := endpoints hfg A
  have contra : f.1 ∈ A → f.2 ∈ A → False := fun h₁ h₂ =>
    hne (card_le_one.mp hs _ (hfem.1.mpr h₁) _ (hfem.2.mpr h₂))
  simp only [Network.boundary, mem_filter] at hsep
  grind

theorem LeafElimination.at_most_one (hp : G.LeafElimination t) (hv : G.Valid t)
    (hn : G.Nonunit) (ht : G.Tree X) (hx : t.leafSet ⊆ X) :
    (G.retain X t.leafSet).card ≤ 1 := by
  induction t with
  | leaf v => exact (card_le_card (G.retain_sub X _)).trans (by simp)
  | join a b ia ib =>
    obtain ⟨ha, hb, hd, hc⟩ := hv
    obtain ⟨fa, fb, hf⟩ := hp
    rw [leafSet_join, union_subset_iff] at hx
    rw [leafSet_join, retain_union]
    have la := ia fa ha hx.1
    have lb := ib fb hb hx.2
    rcases hf with hf | hf
    · rwa [removed ht hn hx.1 hd hc hf la, empty_union]
    · rw [removed ht hn hx.2 hd.symm (by rwa [G.cross_comm]) (by rwa [G.price_comm]) lb, union_empty]
      exact la

/-- A folded tensor for a single surviving output-hull vertex. -/
structure Bag (G : Network V) (X : Finset V) (v : V) (t : JoinTree V) : Prop where
  valid : G.Valid t
  inside : t.leafSet ⊆ X
  saturated : G.Saturated X t.leafSet
  stored : G.retain X t.leafSet = {v}
  leaves : G.LeafElimination t

/-- At a bag the first stage ends; every remaining join is a core join.
The two tree arguments record the full program and its second stage. -/
inductive Trimming (G : Network V) (X : Finset V) : JoinTree V → JoinTree V → Prop
  | bag {v : V} {t : JoinTree V} (h : G.Bag X v t) : G.Trimming X t (leaf v)
  | step {l r p q : JoinTree V} (left : G.Trimming X l p) (right : G.Trimming X r q)
      (valid : G.Valid (join l r)) : G.Trimming X (join l r) (join p q)

theorem Trimming.spec {p : JoinTree V} (h : G.Trimming X t p) :
    G.Valid t ∧ t.leafSet ⊆ X ∧ G.Saturated X t.leafSet ∧
      (G.core X).On p (G.retain X t.leafSet) := by
  induction h with
  | bag h => exact ⟨h.valid, h.inside, h.saturated, trivial, by rw [leafSet_leaf, h.stored]⟩
  | @step l r p q _ _ hv ihl ihr =>
    obtain ⟨_, hl, sl, vl, el⟩ := ihl
    obtain ⟨_, hr, sr, vr, er⟩ := ihr
    have hd := hv.2.2.1
    refine ⟨hv, ?_, ?_, ⟨vl, vr, ?_, ?_⟩, ?_⟩
    · rw [leafSet_join]; exact union_subset hl hr
    · rw [leafSet_join]; exact sl.union sr
    · rw [el, er]; exact hd.mono (G.retain_sub _ _) (G.retain_sub _ _)
    · rw [el, er, sl.cross hd]; exact hv.2.2.2
    · rw [leafSet_join, leafSet_join, retain_union, el, er]

/-- A table of folded subplans, indexed only by the retained vertices. -/
def Stock (G : Network V) (X K : Finset V) (bills : V → ℕ) : Prop :=
  ∀ v ∈ K, ∃ t, G.Bag X v t ∧ G.work t = bills v

theorem Trimming.work {p : JoinTree V} (h : G.Trimming X t p) :
    ∃ bills, G.Stock X p.leafSet bills ∧
      G.work t = (G.core X).work p + ∑ v ∈ p.leafSet, bills v := by
  induction h with
  | @bag v t h =>
    refine ⟨fun _ => G.work t, ?_, by simp [Network.work]⟩
    intro w hw
    simp only [leafSet_leaf, mem_singleton] at hw
    exact ⟨t, hw.symm ▸ h, rfl⟩
  | @step l r p q hl hr hv il ir =>
    obtain ⟨cl, sl, wl⟩ := il
    obtain ⟨cr, sr, wr⟩ := ir
    obtain ⟨_, _, al, _, el⟩ := hl.spec
    obtain ⟨_, _, ar, _, er⟩ := hr.spec
    have hd := hv.2.2.1
    have hd' : Disjoint p.leafSet q.leafSet := by
      rw [el, er]; exact hd.mono (G.retain_sub _ _) (G.retain_sub _ _)
    let c (v : V) := if v ∈ p.leafSet then cl v else cr v
    have cl' (v) (hv : v ∈ p.leafSet) : c v = cl v := ite_eq_left hv
    have cr' (v) (hv : v ∈ q.leafSet) : c v = cr v := ite_eq_right (disjoint_right.mp hd' hv)
    refine ⟨c, ?_, ?_⟩
    · intro v hm
      rw [leafSet_join] at hm
      rcases mem_union.mp hm with hm | hm
      · rw [cl' v hm]; exact sl v hm
      · rw [cr' v hm]; exact sr v hm
    · have hp : (G.core X).price p.leafSet q.leafSet = G.price l.leafSet r.leafSet := by
        rw [price, el, er, al.cross hd]; rfl
      have hs : (G.core X).size (p.leafSet ∪ q.leafSet) = G.size (l.leafSet ∪ r.leafSet) := by
        rw [el, er, ← retain_union, (al.union ar).size]
      rw [Network.work, Network.work, wl, wr, hp, hs, leafSet_join, sum_union hd',
        sum_congr rfl cl', sum_congr rfl cr']
      ring

theorem Min.trim (hm : G.Min t) (hn : G.Nonunit) (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hx : t.leafSet ⊆ X) (hs : G.Saturated X t.leafSet) :
    ∃ p, G.Trimming X t p := by
  have bag {u : JoinTree V} (h : G.Min u) (hu : G.LeafElimination u) (hi : u.leafSet ⊆ X)
      (ha : G.Saturated X u.leafSet) : ∃ p, G.Trimming X u p := by
    have hpos := ha.nonempty ht ho hi (leaf_nonempty u)
    obtain ⟨v, hv⟩ := card_eq_one.mp <| le_antisymm (hu.at_most_one h.valid hn ht hi)
      (card_pos.mpr hpos)
    exact ⟨leaf v, .bag ⟨h.valid, hi, ha, hv, hu⟩⟩
  induction t with
  | leaf => exact bag hm trivial hx hs
  | join a b ia ib =>
    by_cases hf : G.IsFold a.leafSet b.leafSet
    · exact bag hm (hm.fold_all (hm.valid.positive hn) hf) hx hs
    rw [leafSet_join] at hx hs
    have h := hs.split hn hm.valid hf
    obtain ⟨p, hp⟩ := ia hm.left (subset_union_left.trans hx) h.1
    obtain ⟨q, hq⟩ := ib hm.right (subset_union_right.trans hx) h.2
    exact ⟨join p q, .step hp hq hm.valid⟩

/-- Reassemble the same inventory of closed folds in *any* core tree. The
saturation invariant reflects disjointness and thus rules out a hidden
collision of limb vertices between the expanded operands. -/
private theorem replay {p : JoinTree V} {c : V → ℕ} (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hp : (G.core X).Valid p) (stock : G.Stock X p.leafSet c) :
    ∃ t, G.Trimming X t p ∧ G.work t = (G.core X).work p + ∑ v ∈ p.leafSet, c v := by
  induction p with
  | leaf v =>
    obtain ⟨t, h, hc⟩ := stock v (by simp)
    exact ⟨t, .bag h, by simp [work, hc]⟩
  | join p q ip iq =>
    obtain ⟨vp, vq, hd, he⟩ := hp
    rw [leafSet_join] at stock
    obtain ⟨l, hl, wl⟩ := ip vp (fun v hv => stock v (mem_union_left _ hv))
    obtain ⟨r, hr, wr⟩ := iq vq (fun v hv => stock v (mem_union_right _ hv))
    obtain ⟨vl, xl, al, _, el⟩ := hl.spec
    obtain ⟨vr, _, ar, _, er⟩ := hr.spec
    have hd' := al.disjoint ar ht ho xl (by rwa [← el, ← er])
    have hx : (G.core X).cross p.leafSet q.leafSet = G.cross l.leafSet r.leafSet := by
      rw [el, er, al.cross hd']
    have hprice : (G.core X).price p.leafSet q.leafSet = G.price l.leafSet r.leafSet := by
      rw [price, hx]; rfl
    have hs : (G.core X).size (p.leafSet ∪ q.leafSet) = G.size (l.leafSet ∪ r.leafSet) := by
      rw [el, er, ← retain_union, (al.union ar).size]
    refine ⟨join l r, .step hl hr ⟨vl, vr, hd', by rwa [← hx]⟩, ?_⟩
    rw [work, work, wl, wr, hprice, hs, leafSet_join, sum_union hd]
    ring

theorem Stock.expand {K : Finset V} {c : V → ℕ} (hs : G.Stock X K c) (ht : G.Tree X)
    (ho : ∃ v ∈ X, 1 < G.leg v) (hk : K = G.retain X X) (p : JoinTree V)
    (hp : (G.core X).On p K) : ∃ t, G.On t X ∧ G.Trimming X t p ∧
      G.work t = (G.core X).work p + ∑ v ∈ K, c v := by
  obtain ⟨t, hm, hw⟩ := replay ht ho hp.1 (by rwa [hp.2])
  obtain ⟨hv, hx, ha, _, hr⟩ := hm.spec
  have hx' := ht.saturated.subset ha ht ho (Subset.refl X) (by rw [← hk, ← hp.2, hr])
  exact ⟨t, ⟨hv, subset_antisymm hx hx'⟩, hm, by rwa [← hp.2]⟩

/-- Closed limbs can be folded to their own anchors before any Steiner
join. The second stage is an unrestricted optimum of the original network
restricted to the hull; the same fixed first-stage bill lifts every other
feasible plan on that hull, including its root charge. -/
theorem steiner_trimming (ht : G.Tree X) (hn : G.Nonunit) (ho : ∃ v ∈ X, 1 < G.leg v) :
    (G.core X).Tree (G.retain X X) ∧
    ∃ (t p : JoinTree V) (c : V → ℕ), G.Best t X ∧ (G.core X).Best p (G.retain X X) ∧
      G.Trimming X t p ∧ G.Stock X (G.retain X X) c ∧
      G.work t = (G.core X).work p + (∑ v ∈ G.retain X X, c v) ∧
      ∀ q, (G.core X).On q (G.retain X X) → ∃ u, G.On u X ∧ G.Trimming X u q ∧
        G.work u = (G.core X).work q + ∑ v ∈ G.retain X X, c v := by
  obtain ⟨t, hm, rfl⟩ := exists_min ht.2
  obtain ⟨p, hp⟩ := hm.trim hn ht ho (Subset.refl _) ht.saturated
  have best := hm.exact (hm.valid.positive hn).exact
  have on := hp.spec.2.2.2
  obtain ⟨c, stock, hw⟩ := hp.work
  rw [on.2] at stock hw
  have lift := stock.expand ht ho rfl
  refine ⟨⟨?_, p, on⟩, t, p, c, best, ⟨on, ?_⟩, hp, stock, hw, lift⟩
  · intro e he
    have h := ht.1 e (mem_filter.mp he).1
    exact ⟨(endpoints he _).1.mpr h.1, (endpoints he _).2.mpr h.2.1, h.2.2⟩
  · intro q hq
    obtain ⟨u, hu, _, wu⟩ := lift q hq
    have le := best.2 u hu
    rw [hw, wu] at le
    exact Nat.le_of_add_le_add_right le

end JoinOrder.TTN.Network

import JoinOrderNext.H2Native

/-! # Uniform compound streams for a branch released at a non-leaf join
Keep the first sibling fixed. The remaining siblings can include the entire
prepared opposite wing as one frame. A selected branch contains only singleton
siblings; there is no condition on their costs or on the other siblings. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph JoinTree Spine Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {u : V} {T : Finset V}
  {d : Factors p} {xs ys : List (Frame p)} {f : Frame p}

theorem floor_le_pMin (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (u : V) : d.floor ≤ (d.twoPass hg).pMin u := by
  rw [hf]
  exact mul_nonneg (d.base_nn u) (prod_nonneg fun x hx => le_min zero_le_one
    ((d.twoPass hg).nn u x (mem_neighbors.mp hx)))

theorem frame_unique {z : JoinTree V} (hn : (Frame.assemble z xs).leaves.Nodup) :
    xs.Nodup ∧ ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, Frame.needs a b → Frame.needs a c → b = c := by
  rw [Frame.leaves_assemble, List.nodup_append] at hn
  have hd : xs.Pairwise (fun a b => Disjoint a.tree.leafSet b.tree.leafSet) := by
    refine (List.nodup_flatMap.mp hn.2.1).2.imp ?_
    intro a b h
    change List.Disjoint a.tree.leaves b.tree.leaves at h
    simpa [disjoint_left, leafSet, List.disjoint_left] using h
  refine ⟨hd.imp ?_, ?_⟩
  · intro a b h he
    subst b
    exact disjoint_left.mp h a.inside a.inside
  intro a _ b hb c hc hab hac
  by_contra he
  let : Std.Symm (fun a b : Frame p => Disjoint a.tree.leafSet b.tree.leafSet) :=
    ⟨fun _ _ h => h.symm⟩
  exact disjoint_left.mp (hd.forall hb hc he) hab hac

private theorem charges_at_join (l r : JoinTree V) (xs : List (Frame p)) :
    cherries (Frame.assemble (l.join r) xs) = cherries (l.join r) ++
      xs.flatMap (fun x => cherries x.tree) := by
  induction xs generalizing l r with
  | nil => simp
  | cons a xs ih =>
    rw [Frame.assemble_cons, ih]
    change (cherries (l.join r) ++ cherries a.tree) ++ _ = _
    simp

theorem frame_reorder (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    {l r : JoinTree V} (ht : IsValidPlan p (Frame.assemble (l.join r) xs))
    (ho : Frame.Ordered xs) (hp : ys.Perm xs) (hy : Frame.Ordered ys)
    (hc : coefficient (Frame.op d) ys ≤ coefficient (Frame.op d) xs) :
    IsValidPlan p (Frame.assemble (l.join r) ys) ∧
      COut p (Frame.assemble (l.join r) ys) ≤ COut p (Frame.assemble (l.join r) xs) ∧
      (cherries (Frame.assemble (l.join r) ys)).Perm
        (cherries (Frame.assemble (l.join r) xs)) := by
  have hs : Subtree (l.join r) (Frame.assemble (l.join r) xs) := by
    clear ho hp ht hc
    induction xs using List.reverseRecOn with
    | nil => exact .refl _
    | append_singleton ys a ih => rw [Frame.assemble_append]; exact .left ih
  have hon : On p (l.join r).leafSet (l.join r) :=
    ⟨rfl, subtree_nodup hs ht.1.1, subtree_noCrossProducts hs ht.2⟩
  obtain ⟨x, hx, _⟩ := hon.2.2.1
  have hu : x ∈ (l.join r).leafSet := by rw [leafSet_join]; exact mem_union_left _ hx
  obtain ⟨hv, hcost⟩ := Frame.reorder hg (floor_le_pMin d hg hf x) hon hu
    (on_univ_iff_valid.mpr ht) ho (fun _ _ => mem_univ _) hp hy hc
  refine ⟨on_univ_iff_valid.mp hv, hcost, ?_⟩
  rw [charges_at_join, charges_at_join]
  exact (hp.flatMap_right _).append_left _

/-- The selected components are off the path between the two seeds. The
projection starts with an unselected operand; a selected task cannot be
the first operand because the first join would then be a new cherry. -/
structure Released (p : Problem V) (u : V) (T : Finset V) (f : Frame p)
    (xs : List (Frame p)) : Prop where
  anchor : Frame.AtAnchor p univ T u (f :: xs)
  outside : Frame.heavy T f = false

/-- The normalized stream is determined before choosing the opposite pre-support. -/
structure Stream (d : Factors p) (T : Finset V) (bs : List (List (Frame p))) : Prop where
  compound : ∀ b ∈ bs, IK.Block (Frame.op d) Frame.needs b
  ordered : bs.Pairwise (IK.Before (Frame.op d))
  count : bs.length ≤ Fintype.card V
  singleton : ∀ a ∈ bs.flatten, a.tree = .leaf a.child
  covers : (bs.flatten.map Frame.child).toFinset = T

theorem flatten_bound {α : Type*} {bs : List (List α)} (hn : ∀ b ∈ bs, b ≠ []) :
    bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hpos := List.length_pos_iff.mpr (hn b (by simp))
    have := ih (fun a ha => hn a (by simp [ha]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem Released.cover (h : Released p u T f xs) (hb : Branch p u T) :
    ((xs.filter (Frame.heavy T)).map Frame.child).toFinset = T := by
  ext a
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨b, ⟨hbx, ht⟩, rfl⟩
    exact of_decide_eq_true ht
  intro ha
  have mem : a ∈ (Frame.assemble (.leaf u) (f :: xs)).leafSet := by
    rw [h.anchor.valid.1]; exact mem_univ _
  rcases Frame.mem_assemble.mp mem with he | ⟨b,hb',hm⟩
  · obtain rfl : a = u := mem_singleton.mp he
    exact (hb.outside ha).elim
  have hh := (h.anchor.classifies b hb' a hm).mp ha
  have hs := h.anchor.single b hb' hh
  rw [hs, leafSet_leaf, mem_singleton] at hm
  rcases List.mem_cons.mp hb' with rfl | hx
  · simp [h.outside] at hh
  exact ⟨b, ⟨hx,hh⟩,hm.symm⟩

/-- One normal form for a whole released forest, simultaneous over every
completion, with exactly the same foreign subsequence (including the gate).
No block is split at the bridge, and every new physical price is no larger. -/
theorem compound_transfer (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (hb : Branch p u T) (h : Released p u T f xs) :
    ∃ bs, Stream d T bs ∧ ∀ (g : Frame p) (zs : List (Frame p)), Released p u T g zs →
      ∃ ys, ys.Perm zs ∧ Frame.Ordered ys ∧
        ys.filter (fun a => !Frame.heavy T a) = zs.filter (fun a => !Frame.heavy T a) ∧
        bs.flatten = ys.filter (Frame.heavy T) ∧ (∀ b ∈ bs, ∃ l r, ys = l ++ b ++ r) ∧
        IsValidPlan p (Frame.assemble (.leaf u) (g :: ys)) ∧
        COut p (Frame.assemble (.leaf u) (g :: ys)) ≤ COut p (Frame.assemble (.leaf u) (g :: zs)) ∧
        (cherries (Frame.assemble (.leaf u) (g :: ys))).Perm
          (cherries (Frame.assemble (.leaf u) (g :: zs))) := by
  obtain ⟨hn, hu⟩ := frame_unique (xs := xs) (z := (leaf u).join f.tree) h.anchor.valid.2.1
  obtain ⟨bs, norm⟩ := IK.normalizeUniform (Frame.op d) (Frame.heavy T) Frame.needs xs hn hu
  have applyNorm (g : Frame p) (zs : List (Frame p)) (hz : Released p u T g zs) :=
    norm zs (by simpa [List.filter_cons, h.outside, hz.outside] using hz.anchor.same hb hg h.anchor)
      (List.pairwise_cons.mp hz.anchor.order).2
      (fun a ha b hb' => hz.anchor.separate a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb'))
  refine ⟨bs, ?_, ?_⟩
  · obtain ⟨ys, hp, _, _, _, he, hne, hsort, hc⟩ := applyNorm f xs h
    have pm := (hp.filter (Frame.heavy T)).map Frame.child
    have pnd := Frame.projection_nodup T h.anchor.valid.2.1
    simp only [Frame.projection, List.filter_cons, h.outside, Bool.false_eq_true, ite_false] at pnd
    refine ⟨fun b hb => (hc b hb).1, hsort, (flatten_bound hne).trans ?_, ?_, ?_⟩
    · rw [he, ← List.length_map (f := Frame.child), pm.length_eq,
        ← List.toFinset_card_of_nodup pnd]
      exact card_le_univ _
    · rw [he]
      intro a ha
      obtain ⟨hay, hh⟩ := List.mem_filter.mp ha
      exact h.anchor.single a (List.mem_cons_of_mem _ (hp.subset hay)) hh
    · rw [he]
      refine Eq.trans ?_ (h.cover hb)
      ext a; simp only [List.mem_toFinset, pm.mem_iff]
  · intro g zs hz
    obtain ⟨ys, hp, ho, he, hprice, hc, _, _, hl⟩ := applyNorm g zs hz
    exact ⟨ys, hp, ho, he, hc, fun b hb => (hl b hb).2,
      frame_reorder d hg hf (l := .leaf u) (r := g.tree) (on_univ_iff_valid.mp hz.anchor.valid)
        (List.pairwise_cons.mp hz.anchor.order).2 hp ho hprice⟩


private theorem branch_pure (hb : Branch p u T) {t : JoinTree V} (hc : NoCrossProducts p t)
    (hu : u ∉ t.leafSet) (x : V) (hx : x ∈ t.leafSet) (y : V) (hy : y ∈ t.leafSet) :
    x ∈ T ↔ y ∈ T := by
  induction t generalizing x y with
  | leaf a => simp only [leafSet_leaf, mem_singleton] at hx hy; rw [hx, hy]
  | join l r ihl ihr =>
    obtain ⟨⟨a, ha, b, hb', he⟩, hl, hr⟩ := hc
    rw [leafSet_join] at hu hx hy
    have huL : u ∉ l.leafSet := fun h => hu (mem_union_left _ h)
    have huR : u ∉ r.leafSet := fun h => hu (mem_union_right _ h)
    have eq : a ∈ T ↔ b ∈ T := by
      constructor
      · exact fun h => by_contra (fun hn => huR ((hb.boundary a h b he hn) ▸ hb'))
      · exact fun h => by_contra (fun hn => huL ((hb.boundary b h a he.symm hn) ▸ ha))
    have step : ∀ z ∈ l.leafSet ∪ r.leafSet, z ∈ T ↔ a ∈ T := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ihl hl huL z hz a ha
      · exact (ihr hr huR z hz b hb').trans eq.symm
    exact (step x hx).trans (step y hy).symm

/-- A nonempty off-trunk component has no internal preparation: every
nonsingleton sibling in it would force an additional cherry. -/
theorem release_of_exclusion (d : Factors p) (hb : Branch p u T) (hne : T.Nonempty)
    {t : JoinTree V} (h : IsValidPlan p t) (ha : ∀ e ∈ cherries t, Disjoint e T) :
    ∃ (g : Frame p) (zs : List (Frame p)), Released p u T g zs ∧
      COut p (Frame.assemble (.leaf u) (g :: zs)) = COut p t ∧
      (cherries (Frame.assemble (.leaf u) (g :: zs))).Perm (cherries t) ∧
      (g :: zs).map Frame.tree = Frame.siblings u t := by
  obtain ⟨ws,ho,hp,hon,hc,hch,hs⟩ := Frame.decompose (on_univ_iff_valid.mpr h) (mem_univ u)
  have hout (a : Frame p) (hw : a ∈ ws) : u ∉ a.tree.leafSet := by
    intro hu
    have hn := hon.2.1
    rw [Frame.leaves_assemble, leaves_leaf, List.nodup_append] at hn
    exact hn.2.2 u (by simp) u (List.mem_flatMap.mpr ⟨a, hw, by simpa [leafSet] using hu⟩) rfl
  have hall (a : Frame p) (hw : a ∈ ws) (x : V) (hx : x ∈ a.tree.leafSet) :
      x ∈ T ↔ Frame.heavy T a = true := by
    rw [Frame.heavy, decide_eq_true_eq]
    exact branch_pure hb a.legal.2.2 (hout a hw) x hx a.child a.inside
  have hat : Frame.AtAnchor p univ T u ws := by
    refine ⟨ho, hp, hon, hall, ?_, ?_⟩
    · intro a hw hT
      have nil : cherries a.tree = [] := by
        by_contra hn
        obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hn
        have hm : e ∈ cherries a.tree := by simp [he]
        have hsub : Subtree a.tree (Frame.assemble (.leaf u) ws) := by
          have hpr := Frame.proper_operand hw (.leaf u)
          generalize Frame.assemble (.leaf u) ws = z at hpr ⊢
          cases z with
          | leaf _ => contradiction
          | join _ _ => exact Or.elim hpr Subtree.left Subtree.right
        have dis := ha e (hch.subset ((cherries_sublist_of_subtree hsub).subset hm))
        obtain ⟨x, hx, y, _, _, _, rfl⟩ :=
          (cherryMatching d.card_nn a.legal.2.1 a.legal.2.2).1 e hm
        exact disjoint_left.mp dis (mem_insert_self _ _) ((hall a hw x hx).mpr hT)
      obtain ⟨v,hv⟩ := (cherries_eq_nil_iff a.tree).mp nil
      have hm := a.inside
      rw [hv, leafSet_leaf, mem_singleton] at hm
      exact hv.trans (congrArg leaf hm.symm)
    · intro a ha' b hb' hn
      have eq : a.parent ∈ T ↔ a.child ∈ T := by
        constructor
        · exact fun h => by_contra (fun hno => hout a ha' ((hb.boundary _ h _ a.link.2 hno) ▸ a.inside))
        · exact fun h => by_contra (fun hno => hout b hb' ((hb.boundary _ h _ a.link.2.symm hno) ▸
            (show a.parent ∈ b.tree.leafSet from hn)))
      exact Bool.eq_iff_iff.mpr ((hall a ha' _ a.inside).symm.trans (eq.symm.trans (hall b hb' _ hn)))
  cases ws with
  | nil =>
    obtain ⟨a,haT⟩ := hne
    have hm : a ∈ (Frame.assemble (p := p) (.leaf u) []).leafSet := by rw [hon.1]; exact mem_univ _
    obtain rfl : a = u := mem_singleton.mp hm
    exact (hb.outside haT).elim
  | cons g zs =>
    refine ⟨g, zs, ⟨hat, ?_⟩, hc, hch, hs⟩
    apply Bool.eq_false_iff.mpr
    intro hh
    have hsingle := hat.single g List.mem_cons_self hh
    have hm : {u,g.child} ∈ cherries (Frame.assemble (.leaf u) (g :: zs)) := by
      rw [Frame.assemble_cons, hsingle, charges_at_join]
      exact List.mem_append_left _ List.mem_cons_self
    exact disjoint_left.mp (ha _ (hch.subset hm)) (by simp : g.child ∈ ({u,g.child} : Finset V))
      (of_decide_eq_true hh)

end
end JoinOrder.H2

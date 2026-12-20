import JoinOrderNext.H2ForestBase

/-! # Exact two-sided decomposition of a legal cut
Deleting the bridge colors the vertices. A ready word that exhausts a color
class has a fixed set of jobs. Only its topological order and the position
of the bridge endpoint matter, even when the remaining jobs are interleaved. -/

namespace JoinOrder.H2.Forest

open Cutoff QueryGraph JoinTree SimpleGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {root : V → V} {X Y M : Finset V} {l r t : List V}

/-- A ready word with its exact final support. -/
private def Runs (p : Problem V) (root : V → V) (X M : Finset V) (l : List V) : Prop :=
  Ready p root X l ∧ X ∪ l.toFinset = M

private theorem runs_nil : Runs p root X M [] ↔ X = M := by
  simp [Runs, Ready]

private theorem runs_cons {v : V} : Runs p root X M (v :: l) ↔
    v ∉ X ∧ (∃ u ∈ X, Incoming p root v u) ∧ Runs p root (insert v X) M l := by
  simp only [Runs, Ready, List.toFinset_cons, union_insert, insert_union, and_assoc]

private theorem runs_append : Runs p root X M (l ++ r) ↔
    Ready p root X l ∧ Runs p root (X ∪ l.toFinset) M r := by
  induction l generalizing X with
  | nil => simp [Ready]
  | cons v l ih =>
    rw [List.cons_append, runs_cons, ih, Ready, List.toFinset_cons, union_insert, insert_union]
    simp only [and_assoc]

private theorem Runs.subset (h : Runs p root X M l) : X ⊆ M :=
  h.2 ▸ subset_union_left

/-- In a tail that avoids the bridge, the parent and child have the same color.
Thus a ready step extends exactly one side, with the other support unchanged. -/
private theorem split_runs (h : Runs p root (X ∪ Y) univ t) (hx : X ⊆ M) (hy : Y ⊆ Mᶜ)
    (same : ∀ v ∈ t, ∀ u, Incoming p root v u → (v ∈ M ↔ u ∈ M)) :
    ∃ U W, Runs p root X M U ∧ Runs p root Y Mᶜ W ∧
      ∀ b : V → Block V, Weave (U.map b) (W.map b) (t.map b) := by
  induction t generalizing X Y with
  | nil =>
    have all := runs_nil.mp h
    have mem (v : V) : v ∈ X ∨ v ∈ Y := mem_union.mp (all.symm ▸ mem_univ v)
    refine ⟨[], [], runs_nil.mpr (Subset.antisymm hx ?_), runs_nil.mpr (Subset.antisymm hy ?_),
      fun _ => .nil⟩
    · exact fun v hv => (mem v).resolve_right (fun hyv => mem_compl.mp (hy hyv) hv)
    · exact fun v hv => (mem v).resolve_left (fun hxv => mem_compl.mp hv (hx hxv))
  | cons v t ih =>
    obtain ⟨hf, ⟨u, hu, he⟩, ht⟩ := runs_cons.mp h
    have color := same v List.mem_cons_self u he
    have rest := fun a ha => same a (List.mem_cons_of_mem _ ha)
    rcases mem_union.mp hu with hu | hu
    · rw [← insert_union] at ht
      obtain ⟨U, W, hU, hW, hw⟩ := ih ht (insert_subset (color.mpr (hx hu)) hx) hy rest
      exact ⟨v :: U, W, runs_cons.mpr ⟨fun hv => hf (mem_union_left _ hv), ⟨u, hu, he⟩, hU⟩,
        hW, fun b => .left (b v) (hw b)⟩
    · rw [← union_insert] at ht
      have hv : v ∈ Mᶜ := mem_compl.mpr (fun hm => mem_compl.mp (hy hu) (color.mp hm))
      obtain ⟨U, W, hU, hW, hw⟩ := ih ht hx (insert_subset hv hy) rest
      exact ⟨U, v :: W, hU, runs_cons.mpr ⟨fun hv => hf (mem_union_right _ hv), ⟨u, hu, he⟩, hW⟩,
        fun b => .right (b v) (hw b)⟩

/-- Conversely any shuffle is ready: the disjoint final supports guarantee freshness,
and each step already has a parent in its own support. -/
private theorem merge_runs {b : V → Block V} (hb : Function.Injective b)
    (hw : Weave (l.map b) (r.map b) (t.map b))
    (hl : Runs p root X M l) (hr : Runs p root Y Mᶜ r) :
    Runs p root (X ∪ Y) univ t := by
  generalize el : l.map b = L, er : r.map b = R, et : t.map b = T at hw
  induction hw generalizing X Y l r t with
  | nil =>
    simp only [List.map_eq_nil_iff] at el er et
    subst l r t
    rw [runs_nil, runs_nil.mp hl, runs_nil.mp hr, union_compl]
  | left a _ ih =>
    obtain ⟨v, l, rfl, rfl, eL⟩ := List.map_eq_cons_iff.mp el
    obtain ⟨w, t, rfl, he, eT⟩ := List.map_eq_cons_iff.mp et
    obtain rfl := hb he
    obtain ⟨hv, ⟨u, hu, e⟩, hl⟩ := runs_cons.mp hl
    have hnot := fun h => mem_compl.mp (hr.subset h) (hl.subset (mem_insert_self ..))
    refine runs_cons.mpr ⟨fun h => (mem_union.mp h).elim hv hnot, ⟨u, mem_union_left _ hu, e⟩, ?_⟩
    rw [← insert_union]
    exact ih hl hr eL er eT
  | right a _ ih =>
    obtain ⟨v, r, rfl, rfl, eR⟩ := List.map_eq_cons_iff.mp er
    obtain ⟨w, t, rfl, he, eT⟩ := List.map_eq_cons_iff.mp et
    obtain rfl := hb he
    obtain ⟨hv, ⟨u, hu, e⟩, hr⟩ := runs_cons.mp hr
    have hnot := fun h => mem_compl.mp (hr.subset (mem_insert_self ..)) (hl.subset h)
    refine runs_cons.mpr ⟨fun h => (mem_union.mp h).elim hnot hv, ⟨u, mem_union_right _ hu, e⟩, ?_⟩
    rw [← union_insert]
    exact ih hl hr el eR eT

/-- Every job has a parent in the final support. A parent already in the seed
imposes no restriction on the job order. -/
private theorem Runs.jobs (h : Runs p root X M l) :
    l.Perm (M \ X).toList ∧ (∀ v ∈ l, ∃ u ∈ M, Incoming p root v u) := by
  induction l generalizing X with
  | nil => simp [runs_nil.mp h]
  | cons v l ih =>
    have hX := h.subset
    obtain ⟨hv, ⟨u, hu, he⟩, ht⟩ := runs_cons.mp h
    have hm := ht.subset (mem_insert_self ..)
    obtain ⟨hp, ha⟩ := ih ht
    have hn := List.nodup_cons.mpr ⟨show v ∉ l by simp [hp.mem_iff], hp.symm.nodup (nodup_toList _)⟩
    refine ⟨(List.perm_ext_iff_of_nodup hn (nodup_toList _)).mpr ?_, ?_⟩
    · intro a
      by_cases e : a = v <;> simp [e, hp.mem_iff, hm, hv]
    · intro a ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ⟨u, hX hu, he⟩
      · exact ha a ha'

private theorem runs_of_order (hx : X ⊆ M) (hp : l.Perm (M \ X).toList)
    (ha : ∀ v ∈ l, ∃ u ∈ M, Incoming p root v u)
    (ho : l.Pairwise (fun v u => ¬ Incoming p root v u)) : Runs p root X M l := by
  induction l generalizing X with
  | nil =>
    refine runs_nil.mpr (Subset.antisymm hx ?_)
    intro v hv
    by_contra hn
    exact List.not_mem_nil (hp.symm.subset (mem_toList.mpr (mem_sdiff.mpr ⟨hv, hn⟩)))
  | cons v l ih =>
    have mem (a : V) : a ∈ v :: l ↔ a ∈ M ∧ a ∉ X := by simp [hp.mem_iff]
    obtain ⟨hm, hf⟩ := (mem v).mp List.mem_cons_self
    obtain ⟨u, hu, he⟩ := ha v List.mem_cons_self
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ho
    have hux : u ∈ X := by
      by_contra hn
      exact first u ((List.mem_cons.mp ((mem u).mpr ⟨hu, hn⟩)).resolve_left he.1.ne) he
    refine runs_cons.mpr ⟨hf, ⟨u, hux, he⟩, ih (insert_subset hm hx) ?_
      (fun a h => ha a (List.mem_cons_of_mem _ h)) rest⟩
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp (hp.symm.nodup (nodup_toList _))
    refine (List.perm_ext_iff_of_nodup hd (nodup_toList _)).mpr ?_
    intro a
    by_cases e : a = v
    · subst a; simp [hn]
    · simpa [e] using mem a

private theorem side_iff {S : List V} {x : V} (hg : (queryGraph p).IsAcyclic)
    (h : Runs p root X M S) (hx : x ∈ M) :
    Side (Incoming p root) x S l r ↔ Runs p root X M (l ++ r) ∧ x ∈ X ∪ l.toFinset := by
  obtain ⟨hp, ha⟩ := h.jobs
  constructor
  · rintro ⟨he, ho, gate⟩
    refine ⟨runs_of_order h.subset (he.trans hp) (fun v hv => ha v (he.subset hv)) ho, ?_⟩
    by_cases hX : x ∈ X
    · exact mem_union_left _ hX
    · exact mem_union_right _ (List.mem_toFinset.mpr (gate
        (hp.symm.subset (mem_toList.mpr (mem_sdiff.mpr ⟨hx, hX⟩)))))
  · rintro ⟨hw, gate⟩
    refine ⟨hw.jobs.1.trans hp.symm, (hw.1.order hg).2.2, ?_⟩
    intro hs
    exact List.mem_toFinset.mp ((mem_union.mp gate).resolve_left ((h.1.order hg).1 x hs))

variable {k : Cut V} {s : H2.Schedule V}

/-- The two pre-merge supports are connected and disjoint. After the merge
the deleted edge cannot be an incoming edge since its ends are both old. -/
private theorem project (hg : (queryGraph p).IsAcyclic) (h : k.Legal s p) :
    let M := XPBounds.side (queryGraph p) k.x k.y
    k.x ∈ M ∧ k.y ∈ Mᶜ ∧
    ∃ U W, Runs p (k.origin p) (Cut.seed k.a k.b).leafSet M (s.l ++ U) ∧
      Runs p (k.origin p) (Cut.seed k.c k.d).leafSet Mᶜ (s.r ++ W) ∧
      ∀ b : V → Block V, Weave (U.map b) (W.map b) (s.tail.map b) := by
  let M := XPBounds.side (queryGraph p) k.x k.y
  have hn : (k.before s).leaves.Nodup := by
    have hn := h.full.1
    rw [Cut.replay, caterpillar_leaves] at hn
    exact hn.of_append_left
  have hd := children_leafSets_disjoint (k.left s) (k.right s) hn
  have notL := disjoint_right.mp hd h.ymem
  have notR := disjoint_left.mp hd h.xmem
  have hl := h.preL.on_cat h.seedL
  have hr := h.preR.on_cat h.seedR
  have left : (k.left s).leafSet ⊆ M := by
    intro v hv
    exact XPBounds.mem_side.mpr (reachable_delete_of_induce_connected
      (connected_support hl.2.1 hl.2.2) (fun hh => notL hh.2) hv h.xmem)
  have right : (k.right s).leafSet ⊆ Mᶜ := by
    intro v hv
    apply mem_compl.mpr
    intro hv'
    have hxy : (queryGraph p).Adj k.x k.y := ⟨fun eq => notL (eq ▸ h.xmem), h.cross⟩
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg hxy)
    exact (XPBounds.mem_side.mp hv').symm.trans (reachable_delete_of_induce_connected
      (connected_support hr.2.1 hr.2.2) (fun hh => notR hh.1) hv h.ymem)
  have same (v : V) (hv : v ∈ s.tail) (u : V) (he : Incoming p (k.origin p) v u) :
      v ∈ M ↔ u ∈ M := by
    have edge : ((queryGraph p).deleteEdges {s(k.x, k.y)}).Adj u v := by
      refine deleteEdges_adj.mpr ⟨he.1, ?_⟩
      intro eq
      apply (h.afterMerge.order hg).1 v hv
      rw [Cut.before, leafSet_join]
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with heq | heq
      · rw [heq.2]; exact mem_union_right _ h.ymem
      · rw [heq.2]; exact mem_union_left _ h.xmem
    simp only [M, XPBounds.mem_side]
    exact ⟨edge.reachable.trans, edge.symm.reachable.trans⟩
  have ht : Runs p (k.origin p) (k.before s).leafSet univ s.tail :=
    ⟨h.afterMerge, by rw [← caterpillar_leafSet]; exact h.full.2⟩
  rw [Cut.before, leafSet_join] at ht
  obtain ⟨U, W, hU, hW, hw⟩ := split_runs ht left right same
  rw [Cut.left, caterpillar_leafSet] at hU
  rw [Cut.right, caterpillar_leafSet] at hW
  exact ⟨left h.xmem, right h.ymem, U, W, runs_append.mpr ⟨h.preL, hU⟩,
    runs_append.mpr ⟨h.preR, hW⟩, hw⟩

/-- Every legal cut exhausts both components of the deleted bridge, starting
from its two seeds and without any jobs from the other component. -/
theorem side_supports {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
    {k : Cut V} {w : H2.Schedule V} (hg : (queryGraph p).IsAcyclic) (hk : k.Legal w p) :
    let M := XPBounds.side (queryGraph p) k.x k.y
    let X := (Cut.seed k.a k.b).leafSet
    let Y := (Cut.seed k.c k.d).leafSet
    k.x ∈ M ∧ k.y ∈ Mᶜ ∧ ∃ l r : List V, Ready p (k.origin p) X l ∧ X ∪ l.toFinset = M ∧
      Ready p (k.origin p) Y r ∧ Y ∪ r.toFinset = Mᶜ := by
  obtain ⟨hx, hy, U, W, hL, hR, _⟩ := project hg hk
  exact ⟨hx, hy, w.l ++ U, w.r ++ W, hL.1, hL.2, hR.1, hR.2⟩

private theorem join_nodup {a b : JoinTree V} (ha : On p a.leafSet a) (hb : On p b.leafSet b)
    (hx : a.leafSet ⊆ M) (hy : b.leafSet ⊆ Mᶜ) : (a.join b).leaves.Nodup := by
  refine List.nodup_append.mpr ⟨ha.2.1, hb.2.1, ?_⟩
  rintro v hv _ hu rfl
  exact mem_compl.mp (hy (List.mem_toFinset.mpr hu)) (hx (List.mem_toFinset.mpr hv))

private theorem restore {U W : List V} {b : V → Block V} (h : k.Legal s p)
    (hb : Function.Injective b) (hw : Weave (U.map b) (W.map b) (t.map b))
    (hl : Runs p (k.origin p) (Cut.seed k.a k.b).leafSet M (l ++ U))
    (hr : Runs p (k.origin p) (Cut.seed k.c k.d).leafSet Mᶜ (r ++ W))
    (hx : k.x ∈ (Cut.seed k.a k.b).leafSet ∪ l.toFinset)
    (hy : k.y ∈ (Cut.seed k.c k.d).leafSet ∪ r.toFinset) :
    k.Legal ⟨l, r, t⟩ p := by
  obtain ⟨pl, hU⟩ := runs_append.mp hl
  obtain ⟨pr, hW⟩ := runs_append.mp hr
  rw [← caterpillar_leafSet] at hx hy hU hW
  have a := pl.on_cat h.seedL
  have c := pr.on_cat h.seedR
  have hn := join_nodup a c hU.subset hW.subset
  let z := k.before ⟨l, r, t⟩
  have hz : On p z.leafSet z :=
    ⟨rfl, hn, ⟨_, hx, _, hy, h.cross⟩, a.2.2, c.2.2⟩
  have ht : Runs p (k.origin p) z.leafSet univ t := by
    unfold z
    rw [Cut.before, leafSet_join]
    exact merge_runs hb hw hU hW
  refine ⟨h.seedL, h.seedR, pl, pr, hx, hy, h.cross, ht.1, (ht.1.on_cat hz).2.1, ?_⟩
  exact (caterpillar_leafSet z t).trans ht.2

/-- A feasible cut is exactly a pair of gated topological words followed by a
shuffle of their suffixes. The two job lists omit the vertices of the seeds. -/
theorem sides {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} (k : Cut V)
    (hg : (queryGraph p).IsAcyclic) (hk : ∃ w, k.Legal w p) :
    ∃ S T : List V, S.Nodup ∧ T.Nodup ∧ S.length + T.length + 2 ≤ Fintype.card V ∧
      S.Pairwise (fun v u => ¬ Incoming p (k.origin p) v u) ∧
      T.Pairwise (fun v u => ¬ Incoming p (k.origin p) v u) ∧
      ∀ (b : V → Block V), Function.Injective b → ∀ l r tail : List V,
        k.Legal ⟨l, r, tail⟩ p ↔ ∃ U W, Side (Incoming p (k.origin p)) k.x S l U ∧
          Side (Incoming p (k.origin p)) k.y T r W ∧ Weave (U.map b) (W.map b) (tail.map b) := by
  obtain ⟨s, h⟩ := hk
  obtain ⟨xM, yM, U, W, hL, hR, _⟩ := project hg h
  refine ⟨s.l ++ U, s.r ++ W, hL.jobs.1.symm.nodup (nodup_toList _),
    hR.jobs.1.symm.nodup (nodup_toList _), ?_, (hL.1.order hg).2.2, (hR.1.order hg).2.2, ?_⟩
  · have hs := (caterpillar_leafSet _ _).trans hL.2
    have ht := (caterpillar_leafSet _ _).trans hR.2
    have hn := join_nodup (hL.1.on_cat h.seedL) (hR.1.on_cat h.seedR) hs.le ht.le
    have bound := hn.length_le_card
    simp [caterpillar_leaves, Cut.seed] at bound ⊢
    omega
  · intro b hb l r tail
    constructor
    · intro hw
      obtain ⟨_, _, P, Q, hp, hq, weave⟩ := project hg hw
      refine ⟨P, Q, (side_iff hg hL xM).mpr ⟨hp, ?_⟩, (side_iff hg hR yM).mpr ⟨hq, ?_⟩, weave b⟩
      · rw [← caterpillar_leafSet]; exact hw.xmem
      · rw [← caterpillar_leafSet]; exact hw.ymem
    · rintro ⟨P, Q, hp, hq, weave⟩
      obtain ⟨pl, xl⟩ := (side_iff hg hL xM).mp hp
      obtain ⟨pr, yr⟩ := (side_iff hg hR yM).mp hq
      exact restore h hb weave pl pr xl yr

end
end JoinOrder.H2.Forest

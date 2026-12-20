import JoinOrder.AlgebraComplete
import JoinOrder.XPBounds

/-! # The two-seed cut as an affine precedence schedule
A key names two cherries and a bridge. Incoming factors are fixed before
choosing which jobs cross the bridge. In particular a job still has the
same parent if it runs after the bridge. No positivity or division is
required, even when the bridge factor itself is zero. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph JoinTree Spine Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

/-- The parent is the neighbor reachable from the seed without touching the
new vertex. Cutting each incident edge is an equivalent test on a tree. -/
def Incoming (p : Problem V) (root : V → V) (v u : V) : Prop :=
  (queryGraph p).Adj u v ∧ ∀ w,
    ((queryGraph p).deleteEdges {s(w,v)}).Reachable (root v) u

variable {root : V → V} {v u w : V} {X : Finset V}

theorem Incoming.unique (hg : (queryGraph p).IsAcyclic)
    (a : Incoming p root v u) (b : Incoming p root v w) : u = w := by
  by_contra h
  have e : ((queryGraph p).deleteEdges {s(u,v)}).Adj w v := by
    refine deleteEdges_adj.mpr ⟨b.1, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with e | e
    · exact h e.1.symm
    · exact b.1.ne e.1
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg a.1)
    ((a.2 u).symm.trans ((b.2 u).trans e.reachable))

theorem incoming_of_support (hc : AlgebraComplete.Connected p X) (hu : u ∈ X)
    (hr : root v ∈ X) (hv : v ∉ X) (he : (queryGraph p).Adj u v) :
    Incoming p root v u := by
  exact ⟨he, fun _ => reachable_delete_of_induce_connected hc (fun h => hv h.2) hr hu⟩

def incomingOp (d : Factors p) (root : V → V) (v : V) : SpineOp :=
  if h : ∃ u, Incoming p root v u then
    atomicOp (d.q v h.choose) (mul_nonneg (d.base_nn _) (d.edge_nn _
      (mem_queryEdges.mpr ⟨_, _, h.choose_spec.1.ne.symm, h.choose_spec.1.2.symm, rfl⟩)))
  else atomicOp 0 le_rfl

theorem incomingOp_eq (d : Factors p) (hg : (queryGraph p).IsAcyclic)
    (h : Incoming p root v u) : (incomingOp d root v).T = d.q v u := by
  have ex : ∃ w, Incoming p root v w := ⟨u, h⟩
  rw [incomingOp, dite_eq_left ex]
  exact congrArg (d.q v) (ex.choose_spec.unique hg h)

/-- A precedence schedule, including freshness but not completeness. -/
def Ready (p : Problem V) (root : V → V) : Finset V → List V → Prop
  | _, [] => True
  | X, v :: vs => v ∉ X ∧ (∃ u ∈ X, Incoming p root v u) ∧ Ready p root (insert v X) vs

omit [Fintype V] in
private theorem cat_head (t : JoinTree V) (v : V) :
    (t.join (.leaf v)).leafSet = insert v t.leafSet := by
  rw [leafSet_join, leafSet_leaf, union_comm, singleton_union]

theorem ready_of_cat {t : JoinTree V} {vs : List V} (h : On p X (t.caterpillar vs))
    (hr : ∀ v ∈ vs, root v ∈ t.leafSet) : Ready p root t.leafSet vs := by
  induction vs generalizing t with
  | nil => trivial
  | cons v vs ih =>
    have sub : Subtree (t.join (.leaf v)) (t.caterpillar (v :: vs)) := by
      rw [caterpillar_cons]
      generalize t.join (.leaf v) = z
      clear ih h hr
      induction vs using List.reverseRecOn with
      | nil => exact .refl _
      | append_singleton ys a ih => rw [caterpillar_append]; exact .left ih
    have hn := subtree_nodup sub h.2.1
    obtain ⟨⟨u, hu, w, hw, hcross⟩, hc, _⟩ := subtree_noCrossProducts sub h.2.2
    obtain rfl : w = v := mem_singleton.mp hw
    have hv := disjoint_singleton_right.mp (children_leafSets_disjoint t (.leaf w) hn)
    have con := connected_support (List.nodup_append.mp hn).1 hc
    refine ⟨hv, ⟨u, hu, incoming_of_support con hu (hr w List.mem_cons_self) hv
      ⟨fun he => hv (he ▸ hu), hcross⟩⟩, ?_⟩
    rw [← cat_head]
    apply ih h
    intro a ha
    rw [cat_head]
    exact mem_insert_of_mem (hr a (List.mem_cons_of_mem _ ha))

theorem Ready.on_cat {t : JoinTree V} {vs : List V} (h : Ready p root t.leafSet vs)
    (ht : On p t.leafSet t) : On p (t.caterpillar vs).leafSet (t.caterpillar vs) := by
  induction vs generalizing t with
  | nil => exact ht
  | cons v vs ih =>
    obtain ⟨hv, ⟨u, hu, he⟩, hs⟩ := h
    rw [← cat_head] at hs
    apply ih hs
    refine ⟨rfl, ?_, ⟨u, hu, v, by simp, he.1.2⟩, ht.2.2, trivial⟩
    refine List.nodup_append.mpr ⟨ht.2.1, by simp, ?_⟩
    intro a ha b hb hab
    obtain rfl : b = v := List.mem_singleton.mp hb
    exact hv (hab ▸ List.mem_toFinset.mpr ha)

def word {A : Type*} (op : A → SpineOp) (vs : List A) : AffOp :=
  (vs.map (SpineOp.toAff ∘ op)).prod

@[simp] theorem word_nil {A : Type*} (op : A → SpineOp) : word op [] = 1 := rfl

@[simp] theorem word_cons {A : Type*} (op : A → SpineOp) (v : A) (vs : List A) :
    word op (v :: vs) = (op v).toAff * word op vs := rfl

@[simp] theorem word_append {A : Type*} (op : A → SpineOp) (vs ws : List A) :
    word op (vs ++ ws) = word op vs * word op ws := by simp [word]

theorem raw_card (d : Factors p) (hf : d.floor = 0) (X : Finset V) :
    p.card X = d.raw X := by rw [d.card_eq, hf, max_eq_right (d.raw_nn X)]

theorem incoming_charge (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (hc : AlgebraComplete.Connected p X) (hu : u ∈ X) (hv : v ∉ X) (hi : Incoming p root v u) :
    p.card (insert v X) = p.card X * (incomingOp d root v).T := by
  have hl : LeafAt p (insert v X) v u := by
    refine ⟨by simp, mem_insert_of_mem hu, hi.1.symm, ?_⟩
    intro w hw ha
    have hw' := (mem_insert.mp hw).resolve_left ha.ne.symm
    have cv := connected_support (p := p) (t := .leaf v) (by simp) trivial
    exact (connected_crossing_unique hg hc cv (disjoint_coe.mpr
      (disjoint_singleton_right.mpr hv)) hu (by simp) hi.1 hw' (by simp) ha.symm).1
  rw [raw_card d hf, raw_card d hf X, hl.raw d, erase_insert hv, incomingOp_eq d hg hi]

theorem Ready.eval (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    {t : JoinTree V} {vs : List V} (h : Ready p root t.leafSet vs) (ht : On p t.leafSet t) :
    p.card (t.caterpillar vs).leafSet = p.card t.leafSet * (word (incomingOp d root) vs).T ∧
    COut p (t.caterpillar vs) = COut p t + p.card t.leafSet * (word (incomingOp d root) vs).C := by
  induction vs generalizing t with
  | nil => simp
  | cons v vs ih =>
    have hj := (show Ready p root t.leafSet [v] from ⟨h.1, h.2.1, trivial⟩).on_cat ht
    obtain ⟨hv, ⟨u, hu, hi⟩, hs⟩ := h
    have hc := incoming_charge d hg hf (connected_support ht.2.1 ht.2.2) hu hv hi
    rw [← cat_head] at hs
    obtain ⟨ha, hb⟩ := ih hs hj
    have eq : (incomingOp d root v).C = (incomingOp d root v).T := by
      unfold incomingOp
      split <;> rfl
    rw [caterpillar_cons, ha, hb, COut_join, COut_leaf, word_cons, AffOp.mul_T,
      AffOp.mul_C, SpineOp.toAff_T, SpineOp.toAff_C, eq, cat_head, leafSet_leaf,
      union_comm t.leafSet, singleton_union, hc]
    constructor <;> ring


theorem bridge_card (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    {l r : JoinTree V} (h : On p X (l.join r)) {x y : V} (hx : x ∈ l.leafSet)
    (hy : y ∈ r.leafSet) (e : CrossAdj p x y) :
    p.card (l.join r).leafSet = p.card l.leafSet * p.card r.leafSet * d.edge {x,y} := by
  obtain ⟨⟨b, _, hnL, hnR, he⟩, _⟩ := treeEdgeSplit_of_isAcyclic hg h.2.1 h.2.2
  have hd := children_leafSets_disjoint _ _ h.2.1
  have hxy : x ≠ y := fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy)
  have hb : ({x, y} : Finset V) ∈ edgesIn (queryEdges p) (l.leafSet ∪ r.leafSet) := by
    exact mem_filter.mpr ⟨mem_queryEdges.mpr ⟨x, y, hxy, e, rfl⟩,
      insert_subset_iff.mpr ⟨mem_union_left _ hx, singleton_subset_iff.mpr (mem_union_right _ hy)⟩⟩
  rw [he] at hb
  have eq : {x,y} = b := by
    rcases mem_insert.mp hb with eq | hm
    · exact eq
    rcases mem_union.mp hm with hm | hm
    · exact (disjoint_left.mp hd ((mem_filter.mp hm).2 (by simp)) hy).elim
    · exact (disjoint_left.mp hd hx ((mem_filter.mp hm).2 (by simp))).elim
  simp only [leafSet_join, raw_card d hf, Factors.raw, eq, he]
  rw [prod_insert (by simp [hnL, hnR]), prod_union hd,
    prod_union (edgesIn_disjoint (fun _ hm => (queryEdges_card hm).ge) hd)]
  ring

/-- Specify both seed edges and the oriented crossing edge, not any supports. -/
structure Cut (V : Type*) where
  a : V
  b : V
  c : V
  d : V
  x : V
  y : V

/-- Two pre-merge attachment orders and the post-merge interleaving. -/
structure Schedule (V : Type*) where
  l : List V
  r : List V
  tail : List V

namespace Cut

variable (k : Cut V) (s : Schedule V)

def seed (u v : V) : JoinTree V := .join (.leaf u) (.leaf v)

def left := (seed k.a k.b).caterpillar s.l
def right := (seed k.c k.d).caterpillar s.r
def before := (k.left s).join (k.right s)
def replay := (k.before s).caterpillar s.tail

def origin (p : Problem V) (v : V) :=
  if v ∈ XPBounds.side (queryGraph p) k.x k.y then k.a else k.c

/-- All tests are endpoint, parent or list-membership checks. -/
structure Legal (p : Problem V) : Prop where
  seedL : On p (seed k.a k.b).leafSet (seed k.a k.b)
  seedR : On p (seed k.c k.d).leafSet (seed k.c k.d)
  preL : Ready p (k.origin p) (seed k.a k.b).leafSet s.l
  preR : Ready p (k.origin p) (seed k.c k.d).leafSet s.r
  xmem : k.x ∈ (k.left s).leafSet
  ymem : k.y ∈ (k.right s).leafSet
  cross : CrossAdj p k.x k.y
  afterMerge : Ready p (k.origin p) (k.before s).leafSet s.tail
  full : IsFullPlan (k.replay s)

theorem Legal.valid (h : k.Legal s p) : IsValidPlan p (k.replay s) := by
  have hn : (k.before s).leaves.Nodup := by
    have hnd := h.full.1
    rw [replay, caterpillar_leaves] at hnd
    exact (List.nodup_append.mp hnd).1
  have hj : On p (k.before s).leafSet (k.before s) :=
    ⟨rfl, hn, ⟨_, h.xmem, _, h.ymem, h.cross⟩, (h.preL.on_cat h.seedL).2.2,
     (h.preR.on_cat h.seedR).2.2⟩
  exact ⟨h.full, (h.afterMerge.on_cat hj).2.2⟩

theorem of_valid (hg : (queryGraph p).IsAcyclic) (h : IsValidPlan p (k.replay s))
    (hx : k.x ∈ (k.left s).leafSet) (hy : k.y ∈ (k.right s).leafSet)
    (he : CrossAdj p k.x k.y) : k.Legal s p := by
  have init {t : JoinTree V} {vs : List V} (h : On p (t.caterpillar vs).leafSet (t.caterpillar vs)) :
      On p t.leafSet t := by
    induction vs using List.reverseRecOn with
    | nil => exact h
    | append_singleton ys a ih =>
      rw [caterpillar_append, caterpillar_cons, caterpillar_nil] at h
      exact ih (joinChildren h).1
  have hj : On p (k.before s).leafSet (k.before s) := init (vs := s.tail) ⟨rfl, h.1.1, h.2⟩
  obtain ⟨hl, hr, _, hd, _⟩ := joinChildren hj
  have notL := disjoint_right.mp hd hy
  have notR := disjoint_left.mp hd hx
  have membership (v : V) (hv : v ∈ (k.left s).leafSet) : v ∈ XPBounds.side (queryGraph p) k.x k.y :=
    XPBounds.mem_side.mpr (reachable_delete_of_induce_connected
      (connected_support hl.2.1 hl.2.2) (fun hh => notL hh.2) hv hx)
  have exclusion (v : V) (hv : v ∈ (k.right s).leafSet) : v ∉ XPBounds.side (queryGraph p) k.x k.y := by
    intro hv'
    have hxy : (queryGraph p).Adj k.x k.y := ⟨fun eq => notL (eq ▸ hx), he⟩
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hg hxy)
    exact (XPBounds.mem_side.mp hv').symm.trans (reachable_delete_of_induce_connected
      (connected_support hr.2.1 hr.2.2) (fun hh => notR hh.1) hv hy)
  refine ⟨init hl, init hr, ready_of_cat hl ?_, ready_of_cat hr ?_, hx, hy, he,
    ready_of_cat (t := k.before s) (vs := s.tail) (on_univ_iff_valid.mpr h) ?_, h.1⟩
  · intro v hv
    have hm : v ∈ (k.left s).leafSet := by simp [left, caterpillar_leafSet, hv]
    simp [origin, membership v hm, seed]
  · intro v hv
    have hm : v ∈ (k.right s).leafSet := by simp [right, caterpillar_leafSet, hv]
    simp [origin, exclusion v hm, seed]
  · intro v _
    unfold origin
    split <;> simp [before, left, right, caterpillar_leafSet, seed]


def start (p : Problem V) (x y : V) : AffOp :=
  let z := p.card (seed x y).leafSet
  ⟨max 0 z, max 0 z, le_max_left _ _, le_max_left _ _⟩

def arm (d : Factors p) (x y : V) (vs : List V) : AffOp :=
  start p x y * word (incomingOp d (k.origin p)) vs

def price (d : Factors p) : ℚ :=
  let l := k.arm d k.a k.b s.l
  let r := k.arm d k.c k.d s.r
  l.C + r.C + l.T * r.T * d.edge {k.x,k.y} * (1 + (word (incomingOp d (k.origin p)) s.tail).C)

theorem arm_eval (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    {x y : V} {vs : List V} (h : Ready p (k.origin p) (seed x y).leafSet vs)
    (hs : On p (seed x y).leafSet (seed x y)) :
    p.card ((seed x y).caterpillar vs).leafSet = (k.arm d x y vs).T ∧
    COut p ((seed x y).caterpillar vs) = (k.arm d x y vs).C := by
  obtain ⟨hc, hz⟩ := h.eval d hg hf hs
  have hseed : COut p (seed x y) = p.card (seed x y).leafSet := by simp [seed]
  simp only [arm, start, AffOp.mul_C, AffOp.mul_T, max_eq_right (d.card_nn _), hseed, hc, hz, and_self]

theorem Legal.cost (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
    (h : k.Legal s p) : COut p (k.replay s) = k.price s d := by
  have hj : On p (k.before s).leafSet (k.before s) := by
    have hn := h.full.1
    rw [replay, caterpillar_leaves] at hn
    exact ⟨rfl, (List.nodup_append.mp hn).1, ⟨_, h.xmem, _, h.ymem, h.cross⟩,
      (h.preL.on_cat h.seedL).2.2, (h.preR.on_cat h.seedR).2.2⟩
  have hmerge := bridge_card d hg hf hj h.xmem h.ymem h.cross
  obtain ⟨hl, cl⟩ := k.arm_eval d hg hf h.preL h.seedL
  obtain ⟨hr, cr⟩ := k.arm_eval d hg hf h.preR h.seedR
  rw [replay, (h.afterMerge.eval d hg hf hj).2]
  unfold price before left right
  unfold left right at hmerge
  simp only [COut, hmerge, hl, hr, cl, cr]
  ring

/-- Variable count for straight enumeration before rejecting non-edges. -/
def code : V × V × V × V × V × V := (k.a, k.b, k.c, k.d, k.x, k.y)

omit [Fintype V] [DecidableEq V] in
theorem code_injective : Function.Injective (code (V := V)) := by
  rintro ⟨a,b,c,d,x,y⟩ ⟨i,j,l,m,u,v⟩ h
  simpa [code] using h

instance : Fintype (Cut V) := Fintype.ofInjective code code_injective

omit [DecidableEq V] in
theorem card_le : Fintype.card (Cut V) ≤ Fintype.card V ^ 6 := by
  have h := Fintype.card_le_of_injective code (code_injective (V := V))
  simp only [Fintype.card_prod] at h
  convert h using 1
  ring

end Cut

end
end JoinOrder.H2

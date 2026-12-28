import JoinOrderNext.H2ForestGate

/-! # Physical side schedules and bridge scaling

A seed is a single mandatory block; each subsequent block denotes one
vertex with its unique incoming multiplier. Multiplying both seed jobs by
the bridge factor gives exactly that factor times the native cut price. -/

namespace JoinOrder.H2.Forest
open Cutoff AlgebraComplete QueryGraph Spine
open scoped Classical
noncomputable section
variable {V : Type*}

/-- A schedule for one side, with its seed already included. -/
def seeded (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V)
    (a : Block V) : Wing V := fun l r =>
  ∃ i j, Side R x S i j ∧ l = a :: i.map b ∧ r = j.map b

private theorem seeded_splice {R : V → V → Prop} {x : V} {S : List V} {b : V → Block V}
    {a g : Block V} {f w : List (Block V)} :
    splice (seeded R x S b a) g f w ↔ ∃ z, Gated R x S b g f z ∧ w = a :: z := by
  constructor
  · rintro ⟨_, _, q, ⟨i, j, h, rfl, rfl⟩, hw, rfl⟩
    exact ⟨_, ⟨i, j, q, h, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, j, q, h, hw, rfl⟩, rfl⟩
    exact ⟨_, _, q, ⟨i, j, h, rfl, rfl⟩, hw, rfl⟩

theorem matches_seeded {R : V → V → Prop} {x : V} {S : List V} {b : V → Block V}
    {s : Tape V} (a : Block V) (h : ∀ (g : Block V) (f : List (Block V)),
      (∃ w, Gated R x S b g f w ∧ eval w = run (s ++ .path g :: f.map Step.path)) ∧
      ∀ w, Gated R x S b g f w → (run (s ++ .path g :: f.map Step.path)).C ≤ (eval w).C) :
    Matches (seeded R x S b a) (.path a :: s) := by
  intro g f
  have eq : run ((.path a :: s) ++ .path g :: f.map Step.path) =
      affine a * run (s ++ .path g :: f.map Step.path) := by
    simp [run, Step.act]
  rw [eq]
  obtain ⟨⟨w, hw, e⟩, bound⟩ := h g f
  refine ⟨⟨_, seeded_splice.mpr ⟨_, hw, rfl⟩, by rw [eval_cons, e]⟩, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := seeded_splice.mp hz
  rw [eval_cons, AffOp.mul_C, AffOp.mul_C]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound y hy) a.pos.le)

variable [Fintype V] [DecidableEq V] {p : Problem V} (k : Cut V) (d : Factors p)
  (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
  (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e)

private def atom (q : ℚ) (hq : 0 < q) (w : List V) : Block V :=
  ⟨⟨q, q, hq, hq⟩, w⟩

/-- Totalize the lookup only on vertices outside the attachment lists. Every
actual use below has a parent by `Ready`. -/
private def parent (root : V → V) (v : V) :=
  if h : ∃ u, Incoming p root v u then h.choose else v

def vertex (root : V → V) (v : V) : Block V :=
  atom (d.q v (parent (p := p) root v)) (mul_pos (hb v) (he _)) [v]

def attach : V → Block V := vertex d hb he (k.origin p)

theorem attach_word (v : V) : (attach k d hb he v).word = [v] := rfl

theorem attach_injective : Function.Injective (attach k d hb he) := by
  intro v u h
  exact List.singleton_inj.mp (congrArg Block.word h)

include hg in
theorem eval_vertices {root : V → V} {X : Finset V} {l : List V} (h : Ready p root X l) :
    eval (l.map (vertex d hb he root)) = word (incomingOp d root) l := by
  induction l generalizing X with
  | nil => simp [eval]
  | cons v l ih =>
    obtain ⟨_, ⟨u, _, hu⟩, hr⟩ := h
    have ex : ∃ u, Incoming p root v u := ⟨u, hu⟩
    have eq : parent (p := p) root v = u := by
      rw [parent, dite_eq_left ex]
      exact ex.choose_spec.unique hg hu
    have e : (incomingOp d root v).C = (incomingOp d root v).T := by
      unfold incomingOp
      split <;> rfl
    rw [List.map_cons, eval_cons, word_cons, ih hr]
    congr 1
    apply AffOp.ext <;> simp only [vertex, atom, affine, eq, SpineOp.toAff_T,
      SpineOp.toAff_C, e, incomingOp_eq d hg hu]

include hf hb he in
private theorem start_pos (a b : V) : 0 < (Cut.start p a b).T := by
  simp only [Cut.start, max_eq_right (d.card_nn _)]
  rw [raw_card d hf, Factors.raw]
  exact mul_pos (Finset.prod_pos fun i _ => hb i) (Finset.prod_pos fun i _ => he i)

def first (a b : V) : Block V :=
  atom (d.edge {k.x,k.y} * (Cut.start p a b).T)
    (mul_pos (he _) (start_pos d hf hb he a b)) [a, b]

include hg in
private theorem eval_arm (a b : V) {X : Finset V} {l : List V} (h : Ready p (k.origin p) X l) :
    let e := eval (first k d hf hb he a b :: l.map (attach k d hb he))
    e.T = d.edge {k.x,k.y} * (k.arm d a b l).T ∧
    e.C = d.edge {k.x,k.y} * (k.arm d a b l).C := by
  simp only [eval_cons, attach, eval_vertices d hg hb he h, first, atom, affine, Cut.arm,
    AffOp.mul_C, AffOp.mul_T, Cut.start]
  constructor <;> ring

include hg in
theorem scaled_price {l r w : List V} (h : k.Legal ⟨l, r, w⟩ p) :
    total (first k d hf hb he k.a k.b :: l.map (attach k d hb he))
      (first k d hf hb he k.c k.d :: r.map (attach k d hb he))
      (w.map (attach k d hb he)) = d.edge {k.x,k.y} * k.price ⟨l, r, w⟩ d := by
  obtain ⟨tl, cl⟩ := eval_arm k d hg hf hb he k.a k.b h.preL
  obtain ⟨tr, cr⟩ := eval_arm k d hg hf hb he k.c k.d h.preR
  have post : eval (w.map (attach k d hb he)) = word (incomingOp d (k.origin p)) w :=
    eval_vertices d hg hb he h.afterMerge
  simp only [total, tl, cl, tr, cr, post, Cut.price]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem unmap {b : V → Block V} {u v : List V} {w : List (Block V)}
    (h : Weave (u.map b) (v.map b) w) : ∃ t : List V, w = t.map b := by
  generalize eu : u.map b = i at h
  generalize ev : v.map b = j at h
  induction h generalizing u v with
  | nil => exact ⟨[], rfl⟩
  | left _ _ ih =>
    cases u with
    | nil => cases eu
    | cons x u =>
      obtain ⟨rfl, e⟩ := List.cons.inj eu
      obtain ⟨t, rfl⟩ := ih e ev
      exact ⟨x :: t, rfl⟩
  | right _ _ ih =>
    cases v with
    | nil => cases ev
    | cons x v =>
      obtain ⟨rfl, e⟩ := List.cons.inj ev
      obtain ⟨t, rfl⟩ := ih eu e
      exact ⟨x :: t, rfl⟩

include hg in
theorem native_iff {S T : List V} (h : ∀ l r w, k.Legal ⟨l, r, w⟩ p ↔
    ∃ U W, Side (Incoming p (k.origin p)) k.x S l U ∧ Side (Incoming p (k.origin p)) k.y T r W ∧
      Weave (U.map (attach k d hb he)) (W.map (attach k d hb he)) (w.map (attach k d hb he)))
    (z : ℚ) :
    jointly (seeded (Incoming p (k.origin p)) k.x S (attach k d hb he) (first k d hf hb he k.a k.b))
      (seeded (Incoming p (k.origin p)) k.y T (attach k d hb he) (first k d hf hb he k.c k.d)) z ↔
    ∃ w, k.Legal w p ∧ d.edge {k.x,k.y} * k.price w d ≤ z := by
  constructor
  · rintro ⟨_, _, _, _, w, ⟨l, U, hl, rfl, rfl⟩, ⟨r, W, hr, rfl, rfl⟩, hw, le⟩
    obtain ⟨t, rfl⟩ := unmap hw
    have legal := (h l r t).mpr ⟨U, W, hl, hr, hw⟩
    exact ⟨_, legal, (scaled_price k d hg hf hb he legal).symm.trans_le le⟩
  · rintro ⟨⟨l, r, w⟩, legal, le⟩
    obtain ⟨U, W, hl, hr, hw⟩ := (h l r w).mp legal
    exact ⟨_, _, _, _, _, ⟨l, U, hl, rfl, rfl⟩, ⟨r, W, hr, rfl, rfl⟩, hw,
      (scaled_price k d hg hf hb he legal).trans_le le⟩

end
end JoinOrder.H2.Forest

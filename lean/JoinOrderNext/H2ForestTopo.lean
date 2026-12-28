import JoinOrderNext.H2ForestBase

/-! # Compiling a topological forest around one gate

An unmarked component gives a fixed ordered stream. A component containing
the endpoint instead gives a tape with a hole for the gate and its foreign
continuation. Both obey the same uniform comparison against arbitrary
interleavings. Only the unmarked component is released at a parallel node;
stable insertion preserves its internal order even on rank ties.
-/

namespace JoinOrder.H2.Forest
open Cutoff
noncomputable section

namespace Topo
variable {V : Type*} {a : Block V} {u v w p q z f : List (Block V)}

private theorem assoc (h : Weave p q z) (k : Weave z f w) :
    ∃ t, Weave q f t ∧ Weave p t w := by
  induction k generalizing p q with
  | nil => cases h; exact ⟨[], .nil, .nil⟩
  | left a _ ih =>
    cases h with
    | left _ h =>
      obtain ⟨t, ht, hw⟩ := ih h
      exact ⟨t, ht, .left a hw⟩
    | right _ h =>
      obtain ⟨t, ht, hw⟩ := ih h
      exact ⟨_, .left a ht, .right a hw⟩
  | right a _ ih =>
    obtain ⟨t, ht, hw⟩ := ih h
    exact ⟨_, .right a ht, .right a hw⟩

private theorem unassoc (h : Weave q f z) (k : Weave p z w) :
    ∃ t, Weave p q t ∧ Weave t f w := by
  obtain ⟨t, ht, hw⟩ := assoc h.flip k.flip
  exact ⟨t, ht.flip, hw.flip⟩

private theorem replaceLeft (hu : Refines u p) (h : Weave p q z) (k : Weave z f w) :
    ∃ t y, Weave u q t ∧ Weave t f y ∧ Better y w := by
  obtain ⟨_, hr, hw⟩ := assoc h k
  obtain ⟨y, hy, bys⟩ := hu hw
  obtain ⟨t, ht, hy⟩ := unassoc hr hy
  exact ⟨t, y, ht, hy, bys⟩

private theorem insertWeave (h : Weave u v w) (ha : High (rank a) u) :
    Weave (a :: u) v (put a w) := by
  induction h with
  | nil => exact .left a .nil
  | left b h _ =>
    rw [put, ite_eq_right (not_lt.mpr (ha b List.mem_cons_self))]
    exact .left a (.left b h)
  | right b h ih =>
    rw [put]
    split
    · exact .right b (ih ha)
    · exact .left a (.right b h)

private def merge (u v : List (Block V)) := u.foldr put v

private theorem stable (h : Ordered u) (v : List (Block V)) : Weave u v (merge u v) := by
  induction u with
  | nil => exact (Weave.self v).flip
  | cons a u ih => exact insertWeave (ih h.tail) h.high

private theorem ordered (h : Ordered v) (u : List (Block V)) : Ordered (merge u v) := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih.put a

private theorem refineMerge (h : Weave u v w) (hv : Ordered v) : Refines (merge u v) w := by
  induction u generalizing w with
  | nil => rw [h.empty]; exact Refines.refl _
  | cons a u ih =>
    obtain ⟨l, r, y, rfl, rfl, hy⟩ := h.head
    exact (ih (hy.prepend_right l)).free (ordered hv u) a

private theorem expandWeave (h : Weave u v w) (hu : Expansion u p) (hv : Expansion v q) :
    ∃ z, Weave p q z ∧ Expansion w z := by
  induction h generalizing p q with
  | nil => cases hu; cases hv; exact ⟨[], .nil, .nil⟩
  | left a _ ih =>
    cases hu with
    | cons ht he hu =>
      obtain ⟨_, hw, e⟩ := ih hu hv
      exact ⟨_, hw.prepend_left _, .cons ht he e⟩
  | right a _ ih =>
    cases hv with
    | cons ht he hv =>
      obtain ⟨_, hw, e⟩ := ih hu hv
      exact ⟨_, hw.prepend_right _, .cons ht he e⟩

private theorem expandPool (h : Expansion u w) (ht : text p = a.word) (he : eval p = affine a) :
    Expansion (pool a u) (p ++ w) := by
  induction h generalizing p a with
  | nil => exact .cons ht he .nil
  | @cons b bs q w ht' he' h ih =>
    rw [pool]
    split
    · rw [← List.append_assoc]
      exact ih (by simp only [text_append, ht, ht', fuse])
        (by simp only [eval_append, affine_fuse, he, he'])
    · exact .cons ht he (.cons ht' he' h)

private structure Opt (L : List (Block V) → Prop) (u : List (Block V)) : Prop where
  sorted : Ordered u
  realize : ∃ p, L p ∧ Expansion u p
  refine : ∀ ⦃p⦄, L p → Refines u p

variable {L M N : List (Block V) → Prop}

private theorem parallel (hu : Opt L u) (hv : Opt M v)
    (spec : ∀ w, N w ↔ ∃ p q, L p ∧ M q ∧ Weave p q w) : Opt N (merge u v) := by
  refine ⟨ordered hv.sorted _, ?_, ?_⟩
  · obtain ⟨p, hp, ep⟩ := hu.realize
    obtain ⟨q, hq, eq⟩ := hv.realize
    obtain ⟨w, hw, ew⟩ := expandWeave (stable hu.sorted v) ep eq
    exact ⟨w, (spec w).mpr ⟨p, q, hp, hq, hw⟩, ew⟩
  · intro z hz f w hw
    obtain ⟨p, q, hp, hq, h⟩ := (spec z).mp hz
    obtain ⟨_, _, h₁, hw₁, e₁⟩ := replaceLeft (hu.refine hp) h hw
    obtain ⟨_, _, h₂, hw₂, e₂⟩ := replaceLeft (hv.refine hq) h₁.flip hw₁
    obtain ⟨y, hy, e⟩ := refineMerge h₂.flip hv.sorted hw₂
    exact ⟨y, hy, e.trans (e₂.trans e₁)⟩

private theorem serial (hu : Opt L u) (a : Block V)
    (spec : ∀ w, M w ↔ ∃ p, L p ∧ w = a :: p) : Opt M (pool a u) := by
  refine ⟨hu.sorted.pool a, ?_, ?_⟩
  · obtain ⟨p, hp, ep⟩ := hu.realize
    exact ⟨_, (spec _).mpr ⟨p, hp, rfl⟩,
      expandPool (p := [a]) ep (by simp [text]) (by simp [eval])⟩
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := (spec w).mp hw
    exact (refine_pool a _).trans ((hu.refine hp).cons a)

variable {R : V → V → Prop} {S l r : List V} {c : V → Bool} {b : V → Block V} {x : V}

private def Linear (R : V → V → Prop) (S l : List V) : Prop :=
  l.Perm S ∧ l.Pairwise (fun v u => ¬ R v u)

private def Words (R : V → V → Prop) (S : List V) (b : V → Block V)
    (w : List (Block V)) : Prop := ∃ l, Linear R S l ∧ w = l.map b

private def Closed (R : V → V → Prop) (S : List V) (c : V → Bool) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, R v u → c v = c u

private theorem project (h : Linear R S l) (c : V → Bool) :
    Linear R (S.filter c) (l.filter c) := ⟨h.1.filter c, h.2.filter c⟩

private theorem joinOrder (hc : Closed R S c) (hl : l ⊆ S)
    (yes : (l.filter c).Pairwise (fun v u => ¬ R v u))
    (no : (l.filter fun v => !c v).Pairwise (fun v u => ¬ R v u)) :
    l.Pairwise (fun v u => ¬ R v u) := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    have sub : l ⊆ S := fun _ h => hl (List.mem_cons_of_mem _ h)
    have same (u) (hu : u ∈ l) (e : R v u) := hc v (hl List.mem_cons_self) u (sub hu) e
    cases hv : c v <;> simp only [List.filter_cons, hv, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, List.pairwise_cons] at yes no
    · refine List.pairwise_cons.mpr ⟨?_, ih sub yes no.2⟩
      intro u hu e
      exact no.1 _ (List.mem_filter.mpr ⟨hu, by simp [← same u hu e, hv]⟩) e
    · refine List.pairwise_cons.mpr ⟨?_, ih sub yes.2 no⟩
      intro u hu e
      exact yes.1 _ (List.mem_filter.mpr ⟨hu, (same u hu e).symm.trans hv⟩) e

private theorem assemble (hc : Closed R S c)
    (yes : Linear R (S.filter c) (l.filter c))
    (no : Linear R (S.filter fun v => !c v) (l.filter fun v => !c v)) :
    Linear R S l := by
  have h := (List.filter_append_perm c l).symm.trans
    ((yes.1.append no.1).trans (List.filter_append_perm c S))
  exact ⟨h, joinOrder hc h.subset yes.2 no.2⟩

private theorem distribute (c : V → Bool) (b : V → Block V) (l : List V) :
    Weave ((l.filter c).map b) ((l.filter fun v => !c v).map b) (l.map b) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases ha : c a <;> simp only [List.filter_cons, ha, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, List.map_cons]
    · exact .right _ ih
    · exact .left _ ih

private theorem readBack (hb : ∀ v, (b v).word = [v]) (h : Weave (l.map b) (r.map b) w)
    (hl : l ⊆ S.filter c) (hr : r ⊆ S.filter fun v => !c v) :
    (text w).map b = w ∧ (text w).filter c = l ∧ (text w).filter (fun v => !c v) = r := by
  generalize el : l.map b = u at h
  generalize er : r.map b = v at h
  induction h generalizing l r with
  | nil => simp only [List.map_eq_nil_iff] at el er; subst l r; exact ⟨rfl, rfl, rfl⟩
  | left a _ ih =>
    obtain ⟨x, t, rfl, rfl, et⟩ := List.map_eq_cons_iff.mp el
    obtain ⟨hw, hy, hn⟩ := ih (fun _ hm => hl (List.mem_cons_of_mem _ hm)) hr et er
    have hx := (List.mem_filter.mp (hl List.mem_cons_self)).2
    simp [hb, hx, hw, hy, hn]
  | right a _ ih =>
    obtain ⟨x, t, rfl, rfl, et⟩ := List.map_eq_cons_iff.mp er
    obtain ⟨hw, hy, hn⟩ := ih hl (fun _ hm => hr (List.mem_cons_of_mem _ hm)) el et
    have hx := (Bool.not_eq_true' _).mp (List.mem_filter.mp (hr List.mem_cons_self)).2
    simp [hb, hx, hw, hy, hn]

private theorem wordsParallel (hb : ∀ v, (b v).word = [v]) (hc : Closed R S c)
    (w : List (Block V)) : Words R S b w ↔ ∃ p q, Words R (S.filter c) b p ∧
      Words R (S.filter fun v => !c v) b q ∧ Weave p q w := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, _, ⟨_, project hl c, rfl⟩, ⟨_, project hl _, rfl⟩, distribute c b l⟩
  · rintro ⟨_, _, ⟨l, hl, rfl⟩, ⟨r, hr, rfl⟩, hw⟩
    obtain ⟨e, hy, hn⟩ := readBack hb hw hl.1.subset hr.1.subset
    exact ⟨_, assemble hc (hy.symm ▸ hl) (hn.symm ▸ hr), e.symm⟩

private theorem gateParallel (hb : ∀ v, (b v).word = [v]) (hc : Closed R S c)
    (hx : x ∉ S.filter c) (g : Block V) (f w : List (Block V)) :
    Gated R x S b g f w ↔ ∃ p q, Words R (S.filter c) b p ∧
      Gated R x (S.filter fun v => !c v) b g f q ∧ Weave p q w := by
  constructor
  · rintro ⟨l, r, q, ⟨hp, ho, hm⟩, hw, rfl⟩
    have yes := project (R := R) ⟨hp, ho⟩ c
    have no := project (R := R) ⟨hp, ho⟩ (fun v => !c v)
    rw [List.filter_append] at yes no
    obtain ⟨t, ht, hq⟩ := assoc (distribute c b r) hw
    have hh := (distribute c b l).append (Weave.right g hq)
    rw [← List.map_append] at hh
    refine ⟨_, _, ⟨_, yes, rfl⟩, ⟨_, _, t, ⟨no.1, no.2, ?_⟩, ht, rfl⟩, hh⟩
    intro h
    obtain ⟨hs, hc⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨hm hs, hc⟩
  · rintro ⟨_, _, ⟨s, hs, rfl⟩, ⟨l, r, q, ⟨hp, ho, hm⟩, hq, rfl⟩, hw⟩
    obtain ⟨_, _, p, t, he, rfl, hpw, htw⟩ := hw.flip.extract
    obtain ⟨d, e, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp he
    obtain ⟨y, hy, ht⟩ := unassoc hq htw.flip
    obtain ⟨pe, pl, pr⟩ := readBack hb hpw.flip
      (List.Subset.trans (List.subset_append_left _ _) hs.1.subset)
      (List.Subset.trans (List.subset_append_left _ _) hp.subset)
    obtain ⟨ye, yl, yr⟩ := readBack hb hy
      (List.Subset.trans (List.subset_append_right _ _) hs.1.subset)
      (List.Subset.trans (List.subset_append_right _ _) hp.subset)
    have total : Linear R S (text p ++ text y) := by
      apply assemble hc
      · rwa [List.filter_append, pl, yl]
      · rw [List.filter_append, pr, yr]; exact ⟨hp, ho⟩
    refine ⟨_, _, t, ⟨total.1, total.2, ?_⟩, by rwa [ye], by rw [pe]⟩
    intro h
    have hn : c x ≠ true := fun he => hx (List.mem_filter.mpr ⟨h, he⟩)
    have hl := hm (List.mem_filter.mpr ⟨h, by simpa using hn⟩)
    rw [← pr] at hl
    exact (List.mem_filter.mp hl).1

variable {d : V}

private structure Root (R : V → V → Prop) (d : V) (S : List V) : Prop where
  fresh : d ∉ S
  first : ∀ u ∈ S, ¬ R d u
  below : ∀ v ∈ S, ∃ u ∈ d :: S, v ≠ u ∧ R v u

private theorem rootOrder (h : Root R d S) (l : List V) :
    Linear R (d :: S) l ↔ ∃ r, Linear R S r ∧ l = d :: r := by
  constructor
  · rintro ⟨hp, ho⟩
    cases l with
    | nil => simp at hp
    | cons v l =>
      obtain ⟨hv, ht⟩ := List.pairwise_cons.mp ho
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hm
      · exact ⟨l, ⟨hp.cons_inv, ht⟩, rfl⟩
      · obtain ⟨u, hu, hn, e⟩ := h.below v hm
        exact (hv u ((List.mem_cons.mp (hp.symm.subset hu)).resolve_left hn.symm) e).elim
  · rintro ⟨r, ⟨hp, ho⟩, rfl⟩
    exact ⟨hp.cons _, List.pairwise_cons.mpr ⟨fun u hu => h.first u (hp.subset hu), ho⟩⟩

private theorem wordsRoot (h : Root R d S) (b : V → Block V) (w : List (Block V)) :
    Words R (d :: S) b w ↔ ∃ p, Words R S b p ∧ w = b d :: p := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (rootOrder h l).mp hl
    exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, (rootOrder h _).mpr ⟨r, hr, rfl⟩, rfl⟩

private theorem gateRoot (h : Root R d S) (hx : x ∈ d :: S)
    (b : V → Block V) (g : Block V) (f w : List (Block V)) :
    Gated R x (d :: S) b g f w ↔ ∃ p, Gated R x S b g f p ∧ w = b d :: p := by
  constructor
  · rintro ⟨l, r, q, ⟨hp, ho, hm⟩, hw, rfl⟩
    have hxl := hm hx
    cases l with
    | nil => contradiction
    | cons v l =>
      obtain ⟨t, ht, he⟩ := (rootOrder h _).mp ⟨hp, ho⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      refine ⟨_, ⟨l, r, q, ⟨ht.1, ht.2, ?_⟩, hw, rfl⟩, rfl⟩
      intro hn
      exact (List.mem_cons.mp hxl).resolve_left (fun e => h.fresh (e ▸ hn))
  · rintro ⟨_, ⟨l, r, q, ⟨hp, ho, hm⟩, hw, rfl⟩, rfl⟩
    have ht := (rootOrder h _).mpr ⟨_, ⟨hp, ho⟩, rfl⟩
    refine ⟨d :: l, r, q, ⟨ht.1, ht.2, ?_⟩, hw, rfl⟩
    exact fun m => List.mem_cons.mpr ((List.mem_cons.mp m).imp_right hm)

/- The tape and the unmarked stream carry the same vertex budget. A
   nonempty word per block rules out repeated free jobs, including ties. -/
private structure Covers (b : V → Block V) (S : List V) (u : List (Block V)) : Prop where
  perm : (text u).Perm S
  raw : ∀ a ∈ u, a.word ≠ [] ∧ affine a = eval (a.word.map b)

private theorem coversCons (hb : ∀ v, (b v).word = [v]) (hu : Covers b S u) (d : V) :
    Covers b (d :: S) (b d :: u) := by
  refine ⟨by simpa [hb] using hu.perm.cons d, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · simp [hb, eval]
  · exact hu.raw _ hm

private theorem coversPool (h : Covers b S (a :: u)) : Covers b S (pool a u) := by
  induction u generalizing a with
  | nil => exact h
  | cons y u ih =>
    rw [pool]
    split
    · apply ih
      refine ⟨by simpa [fuse] using h.perm, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · obtain ⟨ha, ea⟩ := h.raw a List.mem_cons_self
        have ey := (h.raw y (by simp)).2
        refine ⟨fun he => ha (List.append_eq_nil_iff.mp he).1, ?_⟩
        rw [affine_fuse, ea, ey, ← eval_append, ← List.map_append]
        rfl
      · exact h.raw z (by simp [hm])
    · exact h

private theorem coversAppend {A B : List V} (hu : Covers b A u) (hv : Covers b B v)
    (hp : (A ++ B).Perm S) : Covers b S (u ++ v) := by
  refine ⟨by rw [text_append]; exact (hu.perm.append hv.perm).trans hp, ?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hu.raw a) (hv.raw a)

private theorem weavePerm (h : Weave u v w) : w.Perm (u ++ v) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact ih.cons a
  | right a _ ih => exact (ih.cons a).trans List.perm_middle.symm

private theorem coversMerge (h : Ordered u) (hv : Covers b S (u ++ v)) :
    Covers b S (merge u v) := by
  have p := weavePerm (stable h v)
  exact ⟨(p.flatMap_right Block.word).trans hv.perm, fun a m => hv.raw a (p.subset m)⟩

private theorem compact (hn : (text u).Nodup) (h : ∀ a ∈ u, a.word ≠ []) :
    u.Nodup ∧ u.length ≤ (text u).length := by
  induction u with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons a u ih =>
    rw [text_cons] at hn ⊢
    obtain ⟨_, ht, hd⟩ := List.nodup_append.mp hn
    obtain ⟨hu, hl⟩ := ih ht (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have ha := h a List.mem_cons_self
    refine ⟨List.nodup_cons.mpr ⟨?_, hu⟩, ?_⟩
    · intro hm
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ha
      exact hd v hv v (List.mem_flatMap.mpr ⟨a, hm, hv⟩) rfl
    · have := List.length_pos_of_ne_nil ha
      rw [List.length_cons, List.length_append]
      omega

private theorem budget {s : Tape V} (hs : Covers b S (s.map Step.block)) (hn : S.Nodup) :
    FreeUnique s ∧ s.length ≤ S.length := by
  obtain ⟨hu, hl⟩ := compact (hs.perm.symm.nodup hn) (fun a h => (hs.raw a h).1)
  rw [List.length_map, hs.perm.length_eq] at hl
  refine ⟨?_, hl⟩
  unfold FreeUnique freeList
  apply List.Nodup.sublist _ hu
  clear hu hl hs
  induction s with
  | nil => exact .refl _
  | cons e s ih =>
    cases e with
    | path a => exact ih.cons a
    | free a => exact ih.cons_cons a

open scoped Classical

private def reaches (R : V → V → Prop) (d : V) (S : List V) (v : V) : Prop :=
  Relation.ReflTransGen (fun v u => u ∈ d :: S ∧ v ≠ u ∧ R v u) v d

private def offSide (R : V → V → Prop) (d : V) (S : List V) (x v : V) : Bool :=
  decide (¬ (reaches R d S v ↔ reaches R d S x))

/- The split and the mandatory path depend only on the unweighted forest.
   The first projection orders the unmarked jobs; the second keeps the
   path to the endpoint open for the eventual gate. -/
private def fold (R : V → V → Prop) (x : V) (b : V → Block V) :
    ℕ → List V → List (Block V) × Tape V
  | 0, _ | _ + 1, [] => ([], [])
  | n + 1, d :: S =>
    if ∀ v ∈ S, ∃ u ∈ d :: S, v ≠ u ∧ R v u then
      let tail := fold R x b n S
      let u := pool (b d) tail.1
      (u, if x ∈ d :: S then .path (b d) :: tail.2 else u.map Step.free)
    else
      let c := offSide R d S x
      let u := (fold R x b n ((d :: S).filter c)).1
      let rest := fold R x b n ((d :: S).filter fun v => !c v)
      (merge u rest.1, u.map Step.free ++ rest.2)

private def Plain (R : V → V → Prop) (S : List V) (b : V → Block V)
    (u : List (Block V)) : Prop := Covers b S u ∧ Opt (Words R S b) u

private def Marked (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V)
    (s : Tape V) : Prop := Covers b S (s.map Step.block) ∧ ∀ g f,
    Opt (Gated R x S b g f) (norm (s ++ .path g :: f.map Step.path))

private theorem chain (u : List (Block V)) :
    Opt (fun w => w = u) (norm (u.map Step.path)) := by
  induction u with
  | nil => exact ⟨.nil, ⟨[], rfl, .nil⟩, fun _ e => e.symm ▸ Refines.refl []⟩
  | cons a u ih => exact serial ih a (by simp)

private theorem plainNil : Plain R [] b [] := by
  have h : Words R [] b = fun w => w = [] := by
    funext w; simp [Words, Linear]
  exact ⟨⟨.nil, by simp⟩, h.symm ▸ chain []⟩

private theorem markedNil : Marked R x [] b [] := by
  refine ⟨⟨.nil, by simp⟩, ?_⟩
  intro g f
  have h : Gated R x [] b g f = fun w => w = g :: f := by
    funext w
    apply propext
    constructor
    · rintro ⟨l, r, q, ⟨hp, _, _⟩, hw, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hp.eq_nil
      rw [hw.empty]; rfl
    · rintro rfl
      exact ⟨[], [], f, ⟨.nil, .nil, by simp⟩, (Weave.self f).flip, rfl⟩
  rw [h]
  exact chain (g :: f)

private theorem plainParallel (hb : ∀ v, (b v).word = [v]) (hc : Closed R S c)
    (ha : Plain R (S.filter c) b u) (hd : Plain R (S.filter fun v => !c v) b v) :
    Plain R S b (merge u v) := by
  obtain ⟨cu, hu⟩ := ha
  obtain ⟨cv, hv⟩ := hd
  exact ⟨coversMerge hu.sorted (coversAppend cu cv (List.filter_append_perm c S)),
    parallel hu hv (wordsParallel hb hc)⟩

variable {s : Tape V}

private theorem markedParallel (hb : ∀ v, (b v).word = [v]) (hc : Closed R S c)
    (hx : x ∉ S.filter c) (ha : Plain R (S.filter c) b u)
    (hd : Marked R x (S.filter fun v => !c v) b s) : Marked R x S b (u.map Step.free ++ s) := by
  obtain ⟨cu, hu⟩ := ha
  obtain ⟨cs, hs⟩ := hd
  constructor
  · simpa [List.map_map, Function.comp_def, Step.block] using
      coversAppend cu cs (List.filter_append_perm c S)
  · intro g f
    simpa only [List.append_assoc, norm, List.foldr_append, List.foldr_map, Step.act, merge]
      using parallel hu (hs g f) (gateParallel hb hc hx g f)

private theorem compileRoot (hb : ∀ v, (b v).word = [v]) (h : Root R d S)
    (ih : Plain R S b u ∧ Marked R x S b s) :
    Plain R (d :: S) b (pool (b d) u) ∧ Marked R x (d :: S) b
      (if x ∈ d :: S then .path (b d) :: s else (pool (b d) u).map Step.free) := by
  obtain ⟨⟨cu, hu⟩, ⟨cs, hs⟩⟩ := ih
  have plain : Plain R (d :: S) b (pool (b d) u) :=
    ⟨coversPool (coversCons hb cu d), serial hu (b d) (wordsRoot h b)⟩
  refine ⟨plain, ?_⟩
  split
  · rename_i hx
    exact ⟨coversCons hb cs d, fun g f => serial (hs g f) (b d) (gateRoot h hx b g f)⟩
  · rename_i hx
    have hc : Closed R (d :: S) (fun _ => true) := fun _ _ _ _ _ => rfl
    simpa using markedParallel hb hc (x := x) (by simpa using hx)
      (u := pool (b d) u) (s := []) (by simpa using plain)
      (by simpa using (markedNil (R := R) (x := x) (b := b)))

/- Reachability to the first vertex is constant along each edge. In
   particular, this needs only unique parents inside a topological word;
   the relation need not be globally acyclic or irreflexive. -/
private theorem separate (hu : ∀ v u w, R v u → R v w → u = w)
    (hdFresh : d ∉ S) (hf : ∀ u ∈ S, ¬ R d u)
    (hn : ¬ ∀ v ∈ S, ∃ u ∈ d :: S, v ≠ u ∧ R v u) (x : V) :
    let c := offSide R d S x
    Closed R (d :: S) c ∧ x ∉ (d :: S).filter c ∧
      ((d :: S).filter c).length < (d :: S).length ∧
      ((d :: S).filter fun v => !c v).length < (d :: S).length := by
  intro c
  let reach := reaches R d S
  have same (v u : V) (hm : u ∈ d :: S) (e : R v u) : reach v ↔ reach u := by
    by_cases he : v = u
    · rw [he]
    refine ⟨?_, fun h => .head ⟨hm, he, e⟩ h⟩
    intro h
    rcases h.cases_head with rfl | ⟨w, ⟨_, _, ew⟩, hw⟩
    · exact (hf u ((List.mem_cons.mp hm).resolve_left (Ne.symm he)) e).elim
    · rwa [hu v u w e ew]
  push Not at hn
  obtain ⟨y, hy, ht⟩ := hn
  have hr : reach d := .refl
  have hny : ¬ reach y := by
    intro h
    rcases h.cases_head with rfl | ⟨u, ⟨hm, he, e⟩, _⟩
    · exact hdFresh hy
    · exact ht u hm he e
  have col (v) : c v = decide (¬ (reach v ↔ reach x)) := rfl
  have hc : Closed R (d :: S) c := by
    intro v _ u hm e
    simp only [col, same v u hm e]
  have hd : c y ≠ c d := by by_cases h : reach x <;> simp [col, hr, hny, h]
  have hyx : y ∈ d :: S := List.mem_cons_of_mem _ hy
  have h₁ : (d :: S).filter c ≠ [] := by
    simp only [ne_eq, List.filter_eq_nil_iff, Bool.not_eq_true]
    intro h
    exact hd ((h _ hyx).trans (h _ List.mem_cons_self).symm)
  have h₂ : (d :: S).filter (fun v => !c v) ≠ [] := by
    simp only [ne_eq, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false]
    intro h
    exact hd ((h _ hyx).trans (h _ List.mem_cons_self).symm)
  refine ⟨hc, by simp [c, offSide], ?_⟩
  have h := (List.filter_append_perm c (d :: S)).length_eq
  rw [List.length_append] at h
  have := List.length_pos_of_ne_nil h₁
  have := List.length_pos_of_ne_nil h₂
  omega

private theorem build (hb : ∀ v, (b v).word = [v]) (hu : ∀ v u w, R v u → R v w → u = w)
    (x : V) (n : ℕ) (hn : S.Nodup) (ho : S.Pairwise (fun v u => ¬ R v u)) (hl : S.length ≤ n) :
    Plain R S b (fold R x b n S).1 ∧ Marked R x S b (fold R x b n S).2 := by
  induction n generalizing S with
  | zero =>
    have h : S = [] := by simpa using hl
    subst S
    exact ⟨plainNil, markedNil⟩
  | succ n ih =>
    cases S with
    | nil => exact ⟨plainNil, markedNil⟩
    | cons d S =>
      have ⟨hf, ht⟩ := List.pairwise_cons.mp ho
      have ⟨hd, hs⟩ := List.nodup_cons.mp hn
      rw [fold]
      split
      · rename_i h
        exact compileRoot hb ⟨hd, hf, h⟩ (ih hs ht (by simpa using hl))
      · rename_i h
        obtain ⟨hc, hx, hy, hn'⟩ := separate hu hd hf h x
        have yes := (ih (hn.filter (offSide R d S x)) (ho.filter _) (by omega)).1
        have no := ih (hn.filter (fun v => !offSide R d S x v)) (ho.filter _) (by omega)
        exact ⟨plainParallel hb hc yes no.1, markedParallel hb hc hx yes no.2⟩

end Topo

/-- Compile one cut side before knowing the gate or its foreign chain.
The fuel bounds recursion depth because both parts of each split are proper. -/
def tape {V : Type*} (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V) : Tape V :=
  (Topo.fold R x b S.length S).2

/-- Each block is the exact composition of its input word. The normalized
output is physically attainable and dominates every gated linear extension,
including when the endpoint is absent. -/
theorem tape_spec {V : Type*} (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V)
    (hb : ∀ v, (b v).word = [v]) (hn : S.Nodup)
    (ho : S.Pairwise (fun v u => ¬ R v u)) (hu : ∀ v u w, R v u → R v w → u = w) :
    let s := tape R x S b
    FreeUnique s ∧ s.length ≤ S.length ∧
      (text (s.map Step.block)).Perm S ∧
      (∀ a ∈ s.map Step.block, affine a = eval (a.word.map b)) ∧
      ∀ (g : Block V) (f : List (Block V)),
        (∃ w, Gated R x S b g f w ∧ eval w = run (s ++ .path g :: f.map Step.path)) ∧
        ∀ w, Gated R x S b g f w → (run (s ++ .path g :: f.map Step.path)).C ≤ (eval w).C := by
  obtain ⟨hs, h⟩ := (Topo.build hb hu x S.length hn ho le_rfl).2
  obtain ⟨hf, hl⟩ := Topo.budget hs hn
  refine ⟨hf, hl, hs.perm, fun a ha => (hs.raw a ha).2, ?_⟩
  intro g f
  obtain ⟨w, hw, e⟩ := (h g f).realize
  refine ⟨⟨w, hw, e.realizes.2⟩, ?_⟩
  intro u hu
  obtain ⟨z, hz, he⟩ := (h g f).refine hu (Weave.self u)
  rw [hz.flip.empty] at he
  exact he.cost

/-- The other projection of the same fold supplies a one-seed order. -/
def order {V : Type*} (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V) : List V :=
  text (Topo.fold R x b S.length S).1

theorem order_spec {V : Type*} (R : V → V → Prop) (x : V) (S : List V) (b : V → Block V)
    (hb : ∀ v, (b v).word = [v]) (hn : S.Nodup)
    (ho : S.Pairwise (fun v u => ¬ R v u)) (hu : ∀ v u w, R v u → R v w → u = w) :
    let t := order R x S b
    t.Perm S ∧ t.Pairwise (fun v u => ¬ R v u) ∧
      ∀ l : List V, l.Perm S → l.Pairwise (fun v u => ¬ R v u) → (eval (t.map b)).C ≤ (eval (l.map b)).C := by
  obtain ⟨_, h⟩ := (Topo.build hb hu x S.length hn ho le_rfl).1
  obtain ⟨_, ⟨l, hl, rfl⟩, e⟩ := h.realize
  have eq : order R x S b = l := by
    have read (u : List V) : text (u.map b) = u := by
      induction u with
      | nil => rfl
      | cons a u ih => rw [List.map_cons, text_cons, hb, ih]; rfl
    exact e.realizes.1.symm.trans (read l)
  dsimp only
  rw [eq]
  refine ⟨hl.1,hl.2,?_⟩
  intro w hp ho
  obtain ⟨z,hz,he⟩ := h.refine (show Topo.Words R S b (w.map b) from ⟨w,⟨hp,ho⟩,rfl⟩)
    (Weave.self _)
  rw [hz.flip.empty] at he
  rw [e.realizes.2]
  exact he.cost

end
end JoinOrder.H2.Forest

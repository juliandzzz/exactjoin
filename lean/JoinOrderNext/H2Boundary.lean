import JoinOrderNext.H2FlatLaws

/-! # A split of an arbitrary gated arm

Pick a highest-rank free occurrence. Freeze the sorted pending stream as
mandatory steps so the release cutoff applies even if some pending ranks
are higher. A cutoff before the gate locks a whole nonempty input prefix;
a cutoff after it permits moving just the chosen occurrence to pending.
Both alternatives reduce the number of active steps. -/

namespace JoinOrder.H2.Cutoff
open Spine
noncomputable section
variable {A : Type*} {s t p q : Tape A} {x g : Block A} {u v : List (Block A)}

private theorem put_perm_cons (x : Block A) (v : List (Block A)) :
    (put x v).Perm (x :: v) := by
  induction v with
  | nil => exact .refl _
  | cons y v ih =>
    rw [put]; split
    · exact (ih.cons y).trans (.swap x y v)
    · exact .refl _

private theorem pending_perm (v : List (Block A)) : (norm (v.map Step.free)).Perm v := by
  induction v with
  | nil => exact .nil
  | cons x v ih => exact (put_perm_cons x _).trans (ih.cons x)

private theorem path_ordered (h : Ordered v) : norm (v.map Step.path) = v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.map_cons, norm_cons, Step.act, ih h.tail, h.high.pool_of_low le_rfl]

private theorem freeze (s : Tape A) (g : Block A) (v : List (Block A)) :
    run (s ++ .path g :: v.map Step.free) =
      run (s ++ .path g :: (norm (v.map Step.free)).map Step.path) := by
  have fold (t : Tape A) : norm (s ++ t) = s.foldr Step.act (norm t) := List.foldr_append
  simp only [run, fold, norm_cons, path_ordered (norm_ordered _)]

private theorem relax_tail (h : (t.map Step.block).Perm v) (hw : Schedule (s ++ t) u) :
    Schedule (s ++ v.map Step.free) u := by
  induction s generalizing u with
  | nil => exact schedule_free_iff.mpr (hw.blocks.trans h)
  | cons e s ih =>
    rw [List.cons_append] at hw ⊢
    cases hw with
    | path a hw => exact .path a (ih hw)
    | free a hw => exact .free a (ih hw)

/-- Insert `x` inside the frozen pending tape, then allow all its
occurrences to run freely again. -/
private theorem after_gate (s : Tape A) (x : Block A) (h : ((p ++ q).map Step.block).Perm v) :
    (run (s ++ (x :: v).map Step.free)).C ≤ (run (s ++ p) * affine x * run q).C := by
  obtain ⟨l, hl, _, el⟩ := norm_realizable (s ++ p)
  obtain ⟨r, hr, _, er⟩ := norm_realizable q
  have hw := hl.append (.path x hr)
  rw [List.append_assoc] at hw
  have perm : ((p ++ .path x :: q).map Step.block).Perm (x :: v) := by
    rw [List.map_append, List.map_cons, Step.block]
    rw [List.map_append] at h
    exact List.perm_middle.trans (h.cons x)
  apply (relax_tail perm hw).charge.trans_eq
  rw [eval_append, eval_cons, el, er, mul_assoc]; rfl

private theorem gate_cases (e : s ++ .path g :: t = p ++ q) :
    (∃ l, s = p ++ l ∧ q = l ++ .path g :: t) ∨
    (∃ l, p = s ++ .path g :: l ∧ t = l ++ q) := by
  rcases List.append_eq_append_iff.mp e with ⟨l, rfl, eq⟩ | before
  · cases l with
    | nil => exact .inl ⟨[], by simp, eq.symm⟩
    | cons a l =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact .inr ⟨l, rfl, tail⟩
  · exact .inl before

private theorem pivot (g : Block A) (v : List (Block A))
    (hs : Light (rank x) s) (ht : Light (rank x) t) :
    (run ((s ++ t) ++ .path g :: (x :: v).map Step.free)).C ≤
      (run ((s ++ .free x :: t) ++ .path g :: v.map Step.free)).C ∨
    ∃ a b, s ++ .free x :: t = a ++ b ∧ a ≠ [] ∧
      run ((s ++ .free x :: t) ++ .path g :: v.map Step.free) =
        run a * run (b ++ .path g :: v.map Step.free) := by
  let d := (norm (v.map Step.free)).map Step.path
  have light : Light (rank x) (t ++ .path g :: d) := by
    intro e he
    rcases List.mem_append.mp he with m | m
    · exact ht _ m
    rcases List.mem_cons.mp m with rfl | m
    · trivial
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp m
    trivial
  obtain ⟨p, q, split, lo, hi, eq⟩ := cutoff light
  rw [split] at eq
  have cost : run ((s ++ .free x :: t) ++ .path g :: v.map Step.free) =
      run (s ++ p) * affine x * run q := by
    rw [freeze, List.append_assoc, List.cons_append, split]
    exact release_eval hs lo hi.high eq
  rw [cost]
  rcases gate_cases split with ⟨l, htape, rfl⟩ | ⟨l, rfl, hd⟩
  · have pre : run (s ++ .free x :: p) = run (s ++ p) * affine x := by
      have h := release_eval (q := []) hs lo (by simp [High]) (by simp)
      simpa only [run, List.append_nil, norm_nil, show eval ([] : List (Block A)) = 1 from rfl,
        mul_one] using h
    refine .inr ⟨s ++ .free x :: p, l, by rw [htape, List.append_assoc]; rfl, by simp, ?_⟩
    rw [pre, freeze l]
  · have perm : ((l ++ q).map Step.block).Perm v := by
      rw [← hd]
      simpa [d, List.map_map, Function.comp_def, Step.block] using pending_perm v
    left
    have h := after_gate (p := l) (q := q) ((s ++ t) ++ [.path g]) x perm
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    exact h

private theorem find_pivot (s : Tape A) :
    (innerTape s = s ∧ fixedPost s = []) ∨
    ∃ l x r, s = l ++ .free x :: r ∧ 0 ≤ rank x ∧ Light (rank x) l ∧ Light (rank x) r := by
  classical
  by_cases neg : ∀ a, Step.free a ∈ s → rank a < 0
  · left
    constructor
    · apply List.filter_eq_self.mpr
      rintro (a | a) h
      · rfl
      · exact decide_eq_true (neg a h)
    · apply List.filterMap_eq_nil_iff.mpr
      rintro (a | a) h
      · rfl
      · exact ite_eq_right (not_le.mpr (neg a h))
  push Not at neg
  obtain ⟨y, hy, hy0⟩ := neg
  let jobs := s.toFinset.filter fun e => ∃ a, e = Step.free a
  have mem (a) (ha : Step.free a ∈ s) : Step.free a ∈ jobs :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, a, rfl⟩
  obtain ⟨e, he, mx⟩ := jobs.exists_max_image (rank ∘ Step.block) ⟨_, mem y hy⟩
  obtain ⟨he, x, rfl⟩ := Finset.mem_filter.mp he
  have light : Light (rank x) s := by
    rintro (a | a) h
    · trivial
    · exact mx _ (mem a h)
  obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp he)
  rw [eq] at light
  exact .inr ⟨l, x, r, eq, hy0.trans (mx _ (mem y hy)), light.left, light.right.tail⟩

private theorem insert_locked (hx : 0 ≤ rank x) (h : Locked (s ++ t) p u) :
    ∃ u', Locked (s ++ .free x :: t) p u' ∧ u'.Perm (x :: u) := by
  induction s generalizing p u with
  | nil => exact ⟨_, ⟨.post x h.1, h.2.cons hx⟩, .refl _⟩
  | cons e s ih =>
    obtain ⟨d, hi⟩ := h
    rw [List.cons_append] at d ⊢
    cases d with
    | path a h =>
      obtain ⟨u', ⟨k, hk⟩, perm⟩ := ih ⟨h, hi⟩
      exact ⟨_, ⟨.path a k, hk⟩, perm⟩
    | pre a h =>
      obtain ⟨u', ⟨k, hk⟩, perm⟩ := ih ⟨h, hi⟩
      exact ⟨_, ⟨.pre a k, hk⟩, perm⟩
    | post a h =>
      obtain ⟨u', ⟨k, hk⟩, perm⟩ := ih ⟨h, hi.tail⟩
      exact ⟨_, ⟨.post a k, hk.cons (hi _ List.mem_cons_self)⟩,
        (perm.cons a).trans (.swap _ _ _)⟩

/-- Lift a cut across an omitted occurrence, assigning it to the outer
post list or the fixed inner post list according to its original position. -/
private theorem reinsert {a b : Tape A} (hx : 0 ≤ rank x) (eq : s ++ t = a ++ b)
    (h : Locked a p u) :
    ∃ a' b' u', s ++ .free x :: t = a' ++ b' ∧ Locked a' p u' ∧ innerTape b' = innerTape b ∧
      (u' ++ fixedPost b').Perm (x :: (u ++ fixedPost b)) := by
  rcases List.append_eq_append_iff.mp eq with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · obtain ⟨u', k, perm⟩ := insert_locked hx h
    exact ⟨_, b, u', by rw [List.append_assoc (s : Tape A) (.free x :: l)]; rfl,
      k, rfl, perm.append_right _⟩
  · refine ⟨a, l ++ .free x :: t, u, by rw [List.append_assoc], h, ?_, ?_⟩
    · simp [innerTape, List.filter_append, retain, not_lt.mpr hx]
    · simp only [fixedPost, List.filterMap_append, List.filterMap_cons, ite_eq_left hx]
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle

private theorem lock_prefix (s : Tape A) (h : Locked t p u) : Locked (s ++ t) (s ++ p) u := by
  induction s with
  | nil => exact h
  | cons e s ih =>
    cases e with
    | path a => exact ⟨.path a ih.1, ih.2⟩
    | free a => exact ⟨.pre a ih.1, ih.2⟩

private theorem prefix_cost (s p : Tape A) {x y : AffOp} (h : (run p * x).C ≤ y.C) :
    (run (s ++ p) * x).C ≤ (run s * y).C := by
  calc
    _ ≤ (run s * run p * x).C := by
      rw [AffOp.mul_C, AffOp.mul_C (run s * run p), run_append_T, AffOp.mul_T]
      exact add_le_add (run_append_le s p) le_rfl
    _ ≤ _ := by
      rw [mul_assoc, AffOp.mul_C, AffOp.mul_C (run s) y]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (run_pos s).le)

/-- One-sided split at an input gap. The outer segment may defer only
nonnegative free jobs; all nonnegative inner free jobs are deferred. No uniqueness
of free occurrences or sign restriction on the gate or pending jobs is needed. -/
theorem run_boundary (s : Tape A) (g : Block A) (v : List (Block A)) :
    ∃ a b p u q w, s = a ++ b ∧ Locked a p u ∧ Divide (innerTape b) q w ∧
      (run p * (run q * (affine g * run ((u ++ fixedPost b ++ w ++ v).map Step.free)))).C ≤
        (run (s ++ .path g :: v.map Step.free)).C := by
  rcases find_pivot s with ⟨neg, post⟩ | ⟨l, x, r, rfl, hx, hl, hr⟩
  · obtain ⟨q, w, d, e⟩ := run_gate s g v
    refine ⟨[], s, [], [], q, w, rfl, ⟨.nil, by simp [High]⟩, by rwa [neg], ?_⟩
    rw [post, show run ([] : Tape A) = 1 from rfl, one_mul]
    exact e.le
  rcases pivot g v hl hr with defer | ⟨a, b, eq, ne, charge⟩
  · obtain ⟨a, b, p, u, q, w, eq, lock, d, price⟩ := run_boundary (l ++ r) g (x :: v)
    obtain ⟨a', b', u', split, lock', inner, perm⟩ := reinsert hx eq lock
    refine ⟨a', b', p, u', q, w, split, lock', by rwa [inner], ?_⟩
    have h : (u' ++ fixedPost b' ++ w ++ v).Perm (u ++ fixedPost b ++ w ++ x :: v) :=
      ((perm.append_right w).append_right v).trans List.perm_middle.symm
    rw [run_free_perm h]
    exact price.trans defer
  · obtain ⟨c, d, p, u, q, w, split, lock, inner, price⟩ := run_boundary b g v
    refine ⟨a ++ c, d, a ++ p, u, q, w, by rw [eq, split, List.append_assoc],
      lock_prefix a lock, inner, ?_⟩
    rw [charge]
    exact prefix_cost a p price
termination_by s.length
decreasing_by
  · subst s; simp
  · subst s
    have len := congrArg List.length eq
    have pos := List.length_pos_iff.mpr ne
    simp only [List.length_append, List.length_cons] at len ⊢
    omega

end
end JoinOrder.H2.Cutoff

import JoinOrderNext.H2Flat

/-! # Exact gate and tail laws for unindexed tapes

These laws work on occurrences, without a positivity restriction on ranks,
an injectivity hypothesis on block texts, or a tie-breaking convention. -/

namespace JoinOrder.H2.Cutoff
open Spine
noncomputable section
variable {A : Type*} {s t p q : Tape A} {u v : List (Block A)}

theorem Schedule.blocks {w : List (Block A)} (h : Schedule s w) :
    w.Perm (s.map Step.block) := by
  induction h with
  | nil => exact .nil
  | path a _ ih => exact ih.cons a
  | free a _ ih => exact List.perm_middle.trans (ih.cons a)

theorem schedule_free_iff : Schedule (u.map Step.free) v ↔ v.Perm u := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def, Step.block] using h.blocks
  induction u generalizing v with
  | nil => intro h; simp [List.Perm.eq_nil h, Schedule.nil]
  | cons a u ih =>
    intro h
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (h.symm.subset List.mem_cons_self)
    exact Schedule.free a (ih (List.perm_middle.symm.trans h).cons_inv)

private theorem run_free_le (h : u.Perm v) :
    (run (u.map Step.free)).T = (run (v.map Step.free)).T ∧
    (run (u.map Step.free)).C ≤ (run (v.map Step.free)).C := by
  obtain ⟨x, hx, _, e⟩ := norm_realizable (v.map Step.free)
  have k := schedule_free_iff.mpr ((schedule_free_iff.mp hx).trans h.symm)
  exact ⟨k.multiplier.trans (congrArg AffOp.T e), k.charge.trans_eq (congrArg AffOp.C e)⟩

theorem run_free_perm (h : u.Perm v) : run (u.map Step.free) = run (v.map Step.free) :=
  AffOp.ext (run_free_le h).1 (le_antisymm (run_free_le h).2 (run_free_le h.symm).2)

theorem run_pos (s : Tape A) : 0 < (run s).T := eval_mass_pos _

private theorem run_append (s t : Tape A) :
    (run (s ++ t)).T = (run s * run t).T ∧ (run (s ++ t)).C ≤ (run s * run t).C := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable s
  obtain ⟨y, hy, _, ey⟩ := norm_realizable t
  unfold run
  rw [← ex, ← ey, ← eval_append]
  exact ⟨(hx.append hy).multiplier, (hx.append hy).charge⟩

theorem run_append_le (s t : Tape A) : (run (s ++ t)).C ≤ (run s * run t).C :=
  (run_append s t).2

theorem run_append_T (s t : Tape A) : (run (s ++ t)).T = (run s).T * (run t).T :=
  (run_append s t).1

theorem Divide.append (h : Divide s p u) (k : Divide t q v) : Divide (s ++ t) (p ++ q) (u ++ v) := by
  induction h with
  | nil => exact k
  | path a _ ih => exact .path a ih
  | pre a _ ih => exact .pre a ih
  | post a _ ih => exact .post a ih

theorem Divide.join {x y : List (Block A)} (h : Divide s p u)
    (hx : Schedule p x) (hy : Schedule (u.map Step.free ++ t) y) :
    Schedule (s ++ t) (x ++ y) := by
  induction h generalizing x y with
  | nil => cases hx; exact hy
  | path a _ ih => cases hx with | path _ h => exact .path a (ih h hy)
  | pre a _ ih =>
    cases hx with
    | free _ h =>
      have k := ih h hy
      rw [List.append_assoc] at k ⊢
      exact .free a k
  | post a _ ih =>
    cases hy with
    | free _ h =>
      rw [← List.append_assoc]
      exact .free a (by rw [List.append_assoc]; exact ih hx h)

theorem Divide.mass (h : Divide s p u) : (run s).T = (run p).T * (run (u.map Step.free)).T := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable p
  obtain ⟨y, hy, _, ey⟩ := norm_realizable (u.map Step.free)
  have k : Schedule s (x ++ y) := by
    simpa using h.join (t := []) hx (by simpa using hy)
  unfold run; rw [k.multiplier, eval_append, ex, ey, AffOp.mul_T]

theorem Divide.join_gate {x y : List (Block A)} (h : Divide s p u) (g : Block A)
    (hx : Schedule p x) (hy : Schedule ((u ++ v).map Step.free) y) :
    Schedule (s ++ .path g :: v.map Step.free) (x ++ g :: y) := by
  induction h generalizing x y with
  | nil => cases hx; exact .path g hy
  | path a _ ih => cases hx with | path _ h => exact .path a (ih h hy)
  | pre a _ ih =>
    cases hx with
    | free _ h =>
      have k := ih h hy
      rw [List.append_assoc] at k ⊢
      exact .free a k
  | post a _ ih =>
    cases hy with
    | @free _ l r _ h =>
      have k := ih hx h
      simpa only [List.append_assoc, List.cons_append] using
        (Schedule.free (l := x ++ g :: l) (r := r) a
          (by simpa only [List.append_assoc, List.cons_append] using k :
            Schedule (_ ++ .path g :: v.map Step.free) ((x ++ g :: l) ++ r)))

theorem Divide.gate_le (h : Divide s p u) (g : Block A) (v : List (Block A)) :
    (run (s ++ .path g :: v.map Step.free)).C ≤
      (run p * (affine g * run ((u ++ v).map Step.free))).C := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable p
  obtain ⟨y, hy, _, ey⟩ := norm_realizable ((u ++ v).map Step.free)
  exact (h.join_gate g hx hy).charge.trans_eq (by rw [eval_append, eval_cons, ex, ey]; rfl)

theorem split_run {g : Block A} {w : List (Block A)}
    (hw : Schedule (s ++ .path g :: v.map Step.free) w) :
    ∃ p u x y, Divide s p u ∧ w = x ++ g :: y ∧ Schedule p x ∧
      Schedule ((u ++ v).map Step.free) y := by
  induction s generalizing w with
  | nil => cases hw with | path _ k => exact ⟨[], [], [], _, .nil, rfl, .nil, k⟩
  | cons e s ih =>
    rw [List.cons_append] at hw
    cases hw with
    | path a h =>
      obtain ⟨p, u, x, y, d, rfl, hx, hy⟩ := ih h
      exact ⟨_, _, a :: x, y, .path a d, rfl, .path a hx, hy⟩
    | @free _ l r a h =>
      obtain ⟨p, u, x, y, d, e, hx, hy⟩ := ih h
      have pre (b : List (Block A)) (ex : x = l ++ b) (er : r = b ++ g :: y) :
          ∃ p u x y, Divide (Step.free a :: s) p u ∧ l ++ a :: r = x ++ g :: y ∧
            Schedule p x ∧ Schedule ((u ++ v).map Step.free) y := by
        rw [ex] at hx
        exact ⟨_, _, _, _, .pre a d, by rw [er, List.append_assoc]; rfl, .free a hx, hy⟩
      rcases List.append_eq_append_iff.mp e with ⟨b, ex, er⟩ | ⟨b, el, ey⟩
      · exact pre b ex er
      cases b with
      | nil => exact pre [] (by simpa using el.symm) ey.symm
      | cons c b =>
        obtain ⟨rfl, e⟩ := List.cons.inj ey
        rw [e] at hy
        exact ⟨_, _, x, b ++ a :: r, .post a d, by rw [el, List.append_assoc]; rfl, hx, .free a hy⟩

theorem run_gate (s : Tape A) (g : Block A) (v : List (Block A)) :
    ∃ p u, Divide s p u ∧ (run p * (affine g * run ((u ++ v).map Step.free))).C =
      (run (s ++ .path g :: v.map Step.free)).C := by
  obtain ⟨w, hw, _, e⟩ := norm_realizable (s ++ .path g :: v.map Step.free)
  obtain ⟨p, u, x, y, d, rfl, hx, hy⟩ := split_run hw
  refine ⟨_, _, d, le_antisymm ?_ (d.gate_le g v)⟩
  rw [run, run, run, ← e, eval_append, eval_cons, AffOp.mul_C, AffOp.mul_C, hx.multiplier]
  exact add_le_add hx.charge (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.charge g.pos.le)) (eval x).hT)

end
end JoinOrder.H2.Cutoff

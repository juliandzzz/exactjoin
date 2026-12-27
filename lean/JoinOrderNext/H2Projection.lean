import JoinOrderNext.H2Indexed
import JoinOrderNext.H2IK

/-! # Exact projection through a mandatory gate

An occurrence of the gate splits every schedule into a prefix of selected
jobs and a suffix of the remaining jobs interleaved with the pending tape.
Conversely every independent pair of schedules recombines at that gate.
Only the optional labels on the active arm need to be injective. -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine Finset
noncomputable section

variable {A : Type*} (d : Arm A) {P D : List (Step A)} {x y w : List (Block A)}

def deferred (M : Mask) : Step A → Bool
  | .path _ => false
  | .free b => decide (d.id b ∉ M)

def gateTape (g : Block A) (D : List (Step A)) := d.tape ++ .path g :: D

def postTape (M : Mask) (D : List (Step A)) := d.tape.filter (d.deferred M) ++ D

private theorem join_aux (g : Block A) (M : Mask)
    (hx : Schedule (P.filter (d.active M 0)) x)
    (hy : Schedule (P.filter (d.deferred M) ++ D) y) :
    Schedule (P ++ .path g :: D) (x ++ g :: y) := by
  induction P generalizing x y with
  | nil =>
    cases hx
    exact Schedule.path g hy
  | cons e P ih =>
    cases e with
    | path a =>
      simp only [List.filter_cons, active, retain, deferred, ite_true, Bool.false_eq_true,
        ite_false] at hx hy
      cases hx with
      | path _ h => exact Schedule.path a (ih h hy)
    | free a =>
      by_cases h : d.id a ∈ M
      · simp [active, retain, deferred, h] at hx hy
        cases hx with
        | @free _ l r _ k =>
          have u := ih k hy
          rw [List.append_assoc] at u ⊢
          exact Schedule.free a u
      · simp [active, retain, deferred, h] at hx hy
        cases hy with
        | @free _ l r _ k =>
          have u := ih hx k
          simpa only [List.append_assoc, List.cons_append] using
            (Schedule.free (l := x ++ g :: l) (r := r) a
              (by simpa only [List.append_assoc, List.cons_append] using u :
                Schedule (P ++ .path g :: D) ((x ++ g :: l) ++ r)))

theorem join_gate (g : Block A) (M : Mask)
    (hx : Schedule (d.tape.filter (d.active M 0)) x) (hy : Schedule (d.postTape M D) y) :
    Schedule (d.gateTape g D) (x ++ g :: y) := d.join_aux g M hx hy

private theorem fresh {a b : Block A} (hs : Step.free a :: P <:+ d.tape)
    (hb : Step.free b ∈ P) : d.id b ≠ d.id a := by
  obtain ⟨l, hl⟩ := hs
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hb
  have p := (d.occurs l a _ hl.symm).2.1
  have q := (d.occurs (l ++ .free a :: u) b v (by
    rw [List.append_assoc, List.cons_append]; exact hl.symm)).2.1
  intro eq
  rw [eq, p, List.length_append, List.length_cons] at q
  omega

private theorem unchanged (M N : Mask)
    (h : ∀ b, Step.free b ∈ P → (d.id b ∈ N ↔ d.id b ∈ M)) :
    P.filter (d.active N 0) = P.filter (d.active M 0) ∧
    P.filter (d.deferred N) = P.filter (d.deferred M) := by
  constructor <;> apply List.filter_congr <;> rintro (a | b) he
  · rfl
  · simp [active, retain, h b he]
  · rfl
  · simp [deferred, h b he]


private theorem split_aux (g : Block A) (hs : P <:+ d.tape)
    (hw : Schedule (P ++ .path g :: D) w) :
    ∃ M ⊆ range d.n, ∃ x y, w = x ++ g :: y ∧ Schedule (P.filter (d.active M 0)) x ∧
      Schedule (P.filter (d.deferred M) ++ D) y := by
  induction P generalizing w with
  | nil =>
    cases hw with
    | path _ h => exact ⟨∅, empty_subset _, [], _, rfl, .nil, h⟩
  | cons e P ih =>
    have sub : P <:+ d.tape := (List.suffix_cons e P).trans hs
    rw [List.cons_append] at hw
    cases hw with
    | path b h =>
      obtain ⟨M, hm, x, y, rfl, hx, hy⟩ := ih sub h
      refine ⟨M, hm, b :: x, y, rfl, ?_, ?_⟩
      · exact Schedule.path b hx
      · exact hy
    | @free _ l r a h =>
      obtain ⟨M, hm, x, y, eq, hx, hy⟩ := ih sub h
      have hi := (d.job_at (hs.subset List.mem_cons_self)).1
      have pre (u : List (Block A)) (ex : x = l ++ u) (er : r = u ++ g :: y) :
          ∃ N ⊆ range d.n, ∃ j k, l ++ a :: r = j ++ g :: k ∧
            Schedule ((Step.free a :: P).filter (d.active N 0)) j ∧
            Schedule ((Step.free a :: P).filter (d.deferred N) ++ D) k := by
        obtain ⟨h₁,h₂⟩ := d.unchanged M (insert (d.id a) M) (P := P)
          (fun b hb => by simp [d.fresh hs hb])
        refine ⟨insert (d.id a) M, insert_subset (mem_range.mpr hi) hm, l ++ a :: u, y, ?_, ?_, ?_⟩
        · simp only [er, List.append_assoc, List.cons_append]
        · rw [ex] at hx
          rw [List.filter_cons, h₁, ite_eq_left (by simp [active, retain])]
          exact Schedule.free a hx
        · rw [List.filter_cons, h₂, ite_eq_right (by simp [deferred])]
          exact hy
      rcases List.append_eq_append_iff.mp eq with ⟨u, ex, er⟩ | ⟨u, el, ey⟩
      · exact pre u ex er
      cases u with
      | nil => exact pre [] (by simpa using el.symm) ey.symm
      | cons b u =>
        obtain ⟨rfl, e⟩ := List.cons.inj ey
        obtain ⟨h₁,h₂⟩ := d.unchanged M (M.erase (d.id a)) (P := P)
          (fun c hc => by simp [d.fresh hs hc])
        refine ⟨M.erase (d.id a), (erase_subset _ _).trans hm, x, u ++ a :: r, ?_, ?_, ?_⟩
        · rw [el, List.append_assoc, List.cons_append]
        · rw [List.filter_cons, h₁, ite_eq_right (by simp [active, retain])]
          exact hx
        · rw [e] at hy
          rw [List.filter_cons, h₂, ite_eq_left (by simp [deferred]), List.cons_append]
          exact Schedule.free a hy

theorem split_gate (g : Block A) (h : Schedule (d.gateTape g D) w) :
    ∃ M ⊆ range d.n, ∃ x y, w = x ++ g :: y ∧
      Schedule (d.tape.filter (d.active M 0)) x ∧ Schedule (d.postTape M D) y :=
  d.split_aux g (List.suffix_refl _) h

/-- Optimize each side of a fixed gate cut independently. -/
def via (g : Block A) (D : List (Step A)) (M : Mask) : ℚ :=
  (d.afterCharge M 0 * (affine g * eval (norm (d.postTape M D)))).C

theorem push (g : Block A) (D : List (Step A)) (M : Mask) :
    ∃ w, Schedule (d.gateTape g D) w ∧ (eval w).C = d.via g D M := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable (d.tape.filter (d.active M 0))
  obtain ⟨y, hy, _, ey⟩ := norm_realizable (d.postTape M D)
  exact ⟨_, d.join_gate g M hx hy, by rw [eval_append, eval_cons, ex, ey]; rfl⟩

theorem pull (g : Block A) (h : Schedule (d.gateTape g D) w) :
    ∃ M ⊆ range d.n, d.via g D M ≤ (eval w).C := by
  obtain ⟨M, hm, x, y, rfl, hx, hy⟩ := d.split_gate g h
  refine ⟨M, hm, ?_⟩
  rw [via, afterCharge, eval_append, eval_cons, AffOp.mul_C, AffOp.mul_C, hx.multiplier]
  exact add_le_add hx.charge (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.charge g.pos.le)) (eval x).hT)

end
end JoinOrder.H2.Cutoff.Arm

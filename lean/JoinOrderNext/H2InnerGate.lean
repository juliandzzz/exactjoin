import JoinOrderNext.H2Flat

/-! # A largest negative release across a gate

Subtract the discounted old ungated charge from the new one. A continuation
can only decrease this difference: all lower potentials are monotone in the
inward tape at nonpositive thresholds. If insertion is not last, the barrier
at the physical cut survives gate deletion, so the difference is unchanged. -/

namespace JoinOrder.H2.Cutoff.Inner
open Spine
noncomputable section

variable {A : Type*} {P S : Tape A} {a : Block A}

def shift (P : Tape A) (a : Block A) (S : Tape A) : ℚ :=
  (run (P ++ .free a :: S)).C - a.t * (run (P ++ S)).C

private theorem potential_append (s t : Tape A) {r : ℚ} (hr : r ≤ 0) :
    potential (norm (s ++ t)) r ≤ potential (norm s) r := by
  induction s generalizing r with
  | nil => exact potential_le _ _
  | cons e s ih =>
    cases e with
    | path b =>
      simp only [List.cons_append, norm_cons, Step.act, potential_pool]
      exact min_le_min le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left (ih hr) b.pos.le) le_rfl)
    | free b =>
      simp only [List.cons_append, norm_cons, Step.act, potential_put b (norm_ordered _)]
      split
      · rename_i h
        exact sub_le_sub (mul_le_mul_of_nonneg_left (ih hr) b.pos.le)
          (mul_le_mul_of_nonpos_left (ih (h.trans hr)) (mul_nonpos_of_nonpos_of_nonneg hr b.cost.le))
      · exact ih hr

private theorem shift_append (hl : Light (rank a) P) (ht : a.t < 1) (S D : Tape A) :
    shift P a (S ++ D) ≤ shift P a S := by
  have hr : rank a ≤ 0 := rank_le.mpr (by rw [zero_mul]; exact sub_nonpos.mpr ht.le)
  induction P with
  | nil =>
    have e (q : Tape A) : shift [] a q = a.c * potential (norm q) (rank a) := by
      simp only [shift, run, List.nil_append, norm_cons, Step.act, (eval_put a (norm_ordered q)).2]
      ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (potential_append S D hr) a.cost.le
  | cons e P ih =>
    have bound := ih hl.tail
    cases e with
    | path b =>
      have h := mul_le_mul_of_nonneg_left bound b.pos.le
      simp only [shift, run, List.cons_append, norm_cons, Step.act, eval_pool,
        AffOp.mul_C, affine] at h ⊢
      linarith only [h]
    | free b =>
      have hb : rank b ≤ rank a := hl _ List.mem_cons_self
      have agree (q : Tape A) : potential (norm (P ++ .free a :: q)) (rank b) =
          potential (norm (P ++ q)) (rank b) :=
        (Agree.before (p := .free a :: q) (agree_insert a (norm_ordered q)) P) _ hb
      have pot := potential_append (P ++ S) D (hb.trans hr)
      rw [List.append_assoc] at pot
      have h := mul_le_mul_of_nonneg_left bound b.pos.le
      have k := mul_le_mul_of_nonneg_left pot (mul_nonneg (sub_nonneg.mpr ht.le) b.cost.le)
      simp only [shift, run, List.cons_append, norm_cons, Step.act, (eval_put b (norm_ordered _)).2,
        agree] at h ⊢
      linarith only [h, k]

/-- The gate-independent data for a negative release and the exact binary
recurrence at every gate. The appended jobs may tie the release. -/
theorem insert (ha : rank a < 0) (hl : Light (rank a) (P ++ S)) :
    a.t < 1 ∧ 0 ≤ shift P a S ∧ (run (P ++ .free a :: S)).T = a.t * (run (P ++ S)).T ∧
    ∀ (g : Block A) (D : Tape A), (∀ e ∈ D, ∃ b, e = Step.free b) → Light (rank a) D →
      let T := S ++ .path g :: D
      let V := run (P ++ T)
      (run (P ++ .free a :: T)).C = min (a.t * V.C + shift P a S) (V.C + a.c * V.T) := by
  have ht : a.t < 1 := by
    have h := rank_lt.mp ha
    rw [zero_mul] at h
    exact sub_neg.mp h
  have data : 0 ≤ shift P a S ∧ (run (P ++ .free a :: S)).T = a.t * (run (P ++ S)).T := by
    obtain ⟨p, q, rfl, lo, hi, _⟩ := cutoff hl.right
    obtain ⟨mass, h⟩ := insert_price a hl.left lo hi.high
    refine ⟨?_, mass⟩
    unfold shift run
    rw [h]
    have hw := (run (P ++ p)).hC
    unfold run at hw
    linarith only [mul_nonneg a.cost.le (eval_mass_pos (norm (P ++ p))).le,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hw]
  refine ⟨ht, data.1, data.2, ?_⟩
  intro g D pending hd
  let T := S ++ .path g :: D
  let V := run (P ++ T)
  let F := run (P ++ .free a :: T)
  have pre : F.C ≤ a.t * V.C + shift P a S := by
    have h : F.C - a.t * V.C ≤ shift P a S := shift_append hl.left ht S (.path g :: D)
    linarith only [h]
  have post : F.C ≤ V.C + a.c * V.T := by
    rcases le_total F.C (V.C + a.c * V.T) with h | h
    · exact h
    · exact (post_when_tied (P := P) (S := T) a h).1.le
  refine le_antisymm (le_min pre post) ?_
  have light : Light (rank a) (P ++ S ++ D) := fun e m =>
    (List.mem_append.mp m).elim (hl e) (hd e)
  have trunc (q : Tape A) (_ : q <:+ S) (high : Above (rank a) (norm (q ++ .path g :: D))) :
      High (rank a) (norm q) := by
    apply (high_iff (norm_ordered q)).mpr
    exact le_antisymm (potential_le _ _) ((high_potential high.high).ge.trans
      (potential_append q _ ha.le))
  rcases gate_alternative g a pending light trunc with ⟨eq, _⟩ | ⟨p, q, hs, lo, hi, _, eq, _⟩
  · apply (min_le_right _ _).trans
    change V.C + a.c * V.T ≤ F.C
    change F = V * affine a at eq
    rw [eq, AffOp.mul_C, mul_comm a.c]; exact le_rfl
  · apply (min_le_left _ _).trans
    change a.t * V.C + shift P a S ≤ F.C
    change F.C = a.t * V.C + _ - _ at eq
    rw [eq, hs, shift, run, run, (insert_price a hl.left lo hi).2]
    exact le_of_eq (by ring)

end
end JoinOrder.H2.Cutoff.Inner

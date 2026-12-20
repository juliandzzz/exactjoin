import JoinOrderNext.H2Gate
import JoinOrderNext.H2Indexed
import JoinOrderNext.H2Deletion

/-! # Prefix certificates for indexed offers

An inward cut on the filtered stream lifts to a cut on the original release
tape, but need not be the earliest eligible gap. Minimality is only used in
one direction: every implied lower job lies strictly before that lifted cut.
The insertion constant is independent of the choice of eligible low/high cut.
-/

namespace JoinOrder.H2.Cutoff

open Spine
noncomputable section
variable {A : Type*} {p q : List (Step A)} {w : List (Block A)}

/-- A released occurrence remains present in every physical schedule, even
when its job becomes part of a larger normalized block. -/
theorem Schedule.free_mem {b : Block A} (h : Schedule p w) (hb : Step.free b ∈ p) : b ∈ w := by
  induction h with
  | nil => simp at hb
  | path _ _ ih =>
    exact List.mem_cons_of_mem _ (ih ((List.mem_cons.mp hb).resolve_left (by simp)))
  | @free _ l r a _ ih =>
    rcases List.mem_cons.mp hb with e | m
    · cases e; exact List.mem_append_right _ List.mem_cons_self
    · rcases List.mem_append.mp (ih m) with ml | mr
      · exact List.mem_append_left _ ml
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ mr)

namespace Arm

variable (d : Arm A) {i j : ℕ}

/-- Lift the cut of the filtered stream without identifying its exact release
depth. `k` counts both mandatory and optional entries of the original tape. -/
theorem lift_cut (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (high : High (rank (d.job i)) (norm q)) :
    ∃ k, d.gap i ≤ k ∧ (d.tape.take k).filter (d.lower i) =
      (d.prior i).filter (d.lower i) ++ p ∧ (d.tape.drop k).filter (d.lower i) = q := by
  obtain ⟨l, r, eq, left, right⟩ := List.filter_eq_append_iff.mp split
  let front := d.prior i ++ .free (d.job i) :: l
  have tape : d.tape = front ++ r := by
    have h := d.atJob i hi
    change d.tape = d.prior i ++ .free (d.job i) :: d.later i at h
    rw [h, eq]
    simp only [front, List.append_assoc, List.cons_append]
  have endEq : (d.tape.drop front.length).filter (d.lower i) = q := by
    rw [tape, List.drop_left]; exact right
  refine ⟨front.length, d.gap_min hi ⟨?_, by rwa [endEq]⟩, ?_, endEq⟩
  · simp [front, prior, min_eq_left (d.loc_lt hi).le]
  · rw [tape, List.take_left]
    simp [front, List.filter_append, lower, retain, d.label i hi, ← left]

theorem forced_input (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (high : High (rank (d.job i)) (norm q)) (hij : i < j) (hj : j < d.n)
    (force : d.gap j ≤ d.gap i) :
    Step.free (d.job j) ∈ (d.prior i).filter (d.lower i) ++ p := by
  obtain ⟨k, hk, front, _⟩ := d.lift_cut hi split high
  have lt := ((d.forced_iff hij hj).mp force).trans_le hk
  rw [← front, List.mem_filter]
  refine ⟨?_, by simp [lower, retain, d.label j hj, hij]⟩
  rw [d.atJob j hj, List.take_append]
  apply List.mem_append_right
  have hlen := List.length_take_le (d.loc j) d.tape
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (show k - (d.tape.take (d.loc j)).length ≠ 0 by omega)
  rw [hm]; simp

theorem forced_in_prefix (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (high : High (rank (d.job i)) (norm q))
    (hw : Schedule ((d.prior i).filter (d.lower i) ++ p) w) (hij : i < j) (hj : j < d.n)
    (force : d.gap j ≤ d.gap i) : d.job j ∈ w :=
  hw.free_mem (d.forced_input hi split high hij hj force)

/-- The normalized text contains the job as a contiguous subword. It need
not be a singleton block in the normalized list, because of pooling. -/
theorem forced_word (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (high : High (rank (d.job i)) (norm q)) (hij : i < j) (hj : j < d.n)
    (force : d.gap j ≤ d.gap i) :
    ∃ l r, text (norm ((d.prior i).filter (d.lower i) ++ p)) = l ++ (d.job j).word ++ r := by
  obtain ⟨w, hw, ht, _⟩ := norm_realizable ((d.prior i).filter (d.lower i) ++ p)
  obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp (d.forced_in_prefix hi split high hw hij hj force)
  exact ⟨text l, text r, by rw [← ht, eq, text_append, text_cons, List.append_assoc]⟩

private theorem full_lower (i : ℕ) {s : List (Step A)} (sub : s ⊆ d.tape) :
    s.filter (d.active (Finset.range d.n) (i+1)) = s.filter (d.lower i) := by
  apply List.filter_congr
  rintro (a | b) he
  · rfl
  · simp [active, lower, retain, (d.job_at (sub he)).1]

/-- The full-mask ungated insertion computes exactly this prefix offset. -/
theorem offset_at (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (low : Low (rank (d.job i)) (norm p)) (high : High (rank (d.job i)) (norm q)) :
    let W := eval (norm ((d.prior i).filter (d.lower i) ++ p))
    d.offset i = (d.job i).c * W.T - ((d.job i).t - 1) * W.C := by
  obtain ⟨h₁, h₂⟩ := d.active_split hi (Finset.mem_range.mpr hi)
  have hl : d.prior i ⊆ d.tape := List.take_subset ..
  have hr : d.later i ⊆ d.tape := List.drop_subset ..
  dsimp only
  rw [offset, afterCharge, afterCharge, h₁, h₂, d.full_lower i hl, d.full_lower i hr, split]
  linarith only [(insert_price _ (d.lower_light i hl) low high).2]

/-- Exactly the lower jobs forced by the permutation ideal. -/
def needed (i : ℕ) : Finset ℕ :=
  (Finset.range d.n).filter fun j => i < j ∧ d.gap j ≤ d.gap i

theorem mem_needed : j ∈ d.needed i ↔ i < j ∧ j < d.n ∧ d.gap j ≤ d.gap i := by
  simp only [needed, Finset.mem_filter, Finset.mem_range, and_left_comm]

theorem job_growth (hi : i < d.n) : 1 ≤ (d.job i).t := by
  have h := le_rank.mp (d.growth i hi)
  linarith only [h]

/-- The indexed job as an offer to the positive-stage greedy scan. -/
def offer (i : ℕ) (hi : i < d.n) : Positive.Offer where
  toJob := (d.job i).toJob
  id := i
  need := d.needed i
  s := d.offset i
  growth := d.job_growth hi

/-- Insertion strictly increases the pre-only charge for every continuation
whose pre-only charge is at least that of the witnessing prefix. -/
theorem increment_pos (hi : i < d.n) {W : AffOp} (ht : 0 < W.T)
    (off : d.offset i = (d.job i).c * W.T - ((d.job i).t - 1) * W.C)
    {C : ℚ} (base : W.C ≤ C) : 0 < ((d.job i).t - 1) * C + d.offset i := by
  rw [off]
  linarith only [mul_pos (d.job i).cost ht,
    mul_nonneg (sub_nonneg.mpr (d.job_growth hi)) (sub_nonneg.mpr base)]

theorem prefix_increment (hi : i < d.n) (split : (d.later i).filter (d.lower i) = p ++ q)
    (low : Low (rank (d.job i)) (norm p)) (high : High (rank (d.job i)) (norm q))
    (suffix : AffOp) :
    let W := eval (norm ((d.prior i).filter (d.lower i) ++ p))
    0 < ((d.job i).t - 1) * (W * suffix).C + d.offset i := by
  apply d.increment_pos hi (eval_mass_pos _) (d.offset_at hi split low high)
  exact le_add_of_nonneg_right (mul_nonneg (eval_mass_pos _).le suffix.hC)

private theorem ready_take {M : Finset ℕ} (hm : d.needed i ⊆ M) :
    (d.tape.take (d.gap i)).filter (d.active M (i+1)) =
      (d.tape.take (d.gap i)).filter (d.lower i) := by
  apply List.filter_congr
  rintro (a | b) he
  · rfl
  obtain ⟨l, r, h⟩ := List.mem_iff_append.mp he
  have eq : d.tape = l ++ .free b :: (r ++ d.tape.drop (d.gap i)) := by
    rw [← List.cons_append, ← List.append_assoc, ← h, List.take_append_drop]
  obtain ⟨hb, hl, _⟩ := d.occurs _ _ _ eq
  have inside : d.loc (d.id b) < d.gap i := by
    have len := List.length_take_le (d.gap i) d.tape
    rw [h, List.length_append, List.length_cons] at len
    omega
  simp only [active, lower, retain, decide_eq_decide]
  exact ⟨fun h => h.1, fun h => ⟨h, hm (d.mem_needed.mpr ⟨h, hb, (d.forced_iff h hb).mpr inside⟩)⟩⟩

private theorem high_join {r : ℚ} (hp : High r (norm p)) (hq : High r (norm q)) :
    High r (norm (p ++ q)) := by
  rw [high_iff (norm_ordered _), agree_trunc p hq r le_rfl]
  exact high_potential hp

/-- There is a common pre-only prefix price for every ready set of lower
jobs. Cut *inside* the earliest eligible prefix so tied lower jobs beyond
the gap need not be selected. No ideal assumption on the ready set is needed. -/
theorem ready_prefix (hi : i < d.n) :
    ∃ W : AffOp, 0 < W.T ∧ d.offset i = (d.job i).c * W.T - ((d.job i).t - 1) * W.C ∧
      ∀ M : Finset ℕ, d.needed i ⊆ M → ∃ R : AffOp, d.afterCharge M (i+1) = W * R := by
  let front := d.tape.take (d.gap i)
  let back := d.tape.drop (d.gap i)
  let inner := front.drop (d.loc i + 1)
  have gap := (d.gap_spec hi).1
  have tape : front ++ back = d.tape := List.take_append_drop ..
  have later : d.later i = inner ++ back := by
    unfold Arm.later
    conv_lhs => rw [← tape]
    exact List.drop_append_of_le_length (by simp [front, d.gap_le hi]; omega)
  have release : front = d.prior i ++ .free (d.job i) :: inner := by
    have h := d.atJob i hi
    change d.tape = d.prior i ++ .free (d.job i) :: d.later i at h
    rw [later, ← List.cons_append, ← List.append_assoc] at h
    exact List.append_cancel_right (tape.trans h)
  have sub : inner ⊆ d.tape :=
    fun _ he => List.take_subset _ d.tape (List.drop_subset _ front he)
  have light := d.lower_light i sub
  obtain ⟨p, q, split, low, high, _⟩ := cutoff light
  let P := (d.prior i).filter (d.lower i)
  have cut : (d.later i).filter (d.lower i) = p ++ (q ++ back.filter (d.lower i)) := by
    rw [later, List.filter_append, split, List.append_assoc]
  have off := d.offset_at hi cut low (high_join high.high (d.gap_spec hi).2)
  refine ⟨eval (norm (P ++ p)), eval_mass_pos _, off, ?_⟩
  intro M hm
  have hl : Light (rank (d.job i)) (P ++ p) := by
    rw [split] at light
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact d.lower_light i (List.take_subset _ d.tape) _ he
    · exact light.left _ he
  have hf : front.filter (d.active M (i+1)) = (P ++ p) ++ q := by
    rw [show front.filter _ = front.filter (d.lower i) from d.ready_take hm, release, List.filter_append,
      List.filter_cons, ite_eq_right (by simp [lower, retain, d.label i hi]), split, List.append_assoc]
  let rest := back.filter (d.active M (i+1))
  refine ⟨eval (norm (q ++ rest)), ?_⟩
  unfold afterCharge
  conv_lhs => rw [← tape, List.filter_append, hf, List.append_assoc]
  exact (append_barrier hl (high_join high.high (d.active_high M hi))).2

/-- An offer is proper whenever the state records the actual normalized
pre-only charge for its chosen set. Extra nonnegative pre-only charges are fine. -/
theorem offer_proper (hi : i < d.n) (z : Positive.State)
    (base : (d.afterCharge z.chosen (i+1)).C ≤ z.C - z.Q) : Positive.Proper (d.offer i hi) z := by
  intro ready
  obtain ⟨W, ht, off, h⟩ := d.ready_prefix hi
  obtain ⟨R, hR⟩ := h z.chosen ready
  have le : W.C ≤ (d.afterCharge z.chosen (i+1)).C := by
    rw [hR, AffOp.mul_C]
    exact le_add_of_nonneg_right (mul_nonneg ht.le R.hC)
  exact (d.increment_pos hi ht off (le.trans base)).le

end Arm
end
end JoinOrder.H2.Cutoff

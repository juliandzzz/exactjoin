import JoinOrderNext.H2Native
import JoinOrderNext.H2Envelope

/-! # A rank cut for interleaved release continuations

For a fixed core order choose a cut whose left suffixes are all low and whose
right prefixes are all high. Every low foreign atom still to the right of that
cut can be extracted, one at a time, without increasing the charge.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

def H (op : A → SpineOp) (r : ℚ) (xs : List A) : ℚ :=
  (word op xs).T - r * (word op xs).C

def Low (op : A → SpineOp) (r : ℚ) (a : A) : Prop :=
  (op a).T - 1 ≤ r * (op a).C

def other (k : A → Bool) : A → Bool := fun x => !k x

variable {op : A → SpineOp} {r : ℚ} {k : A → Bool} {xs ys zs : List A}

theorem word_perm (op : A → SpineOp) (p : xs.Perm ys) : (word op xs).T = (word op ys).T := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; ring
  | trans _ _ h g => exact h.trans g

theorem H_append (op : A → SpineOp) (r : ℚ) (xs ys : List A) :
    H op r (xs ++ ys) = H op r xs + (word op xs).T * (H op r ys - 1) := by
  simp [H]; ring

theorem H_low (h : ∀ a ∈ ys, Low op r a) (xs : List A) : H op r (xs ++ ys) ≤ H op r xs := by
  induction ys generalizing xs with
  | nil => simp
  | cons a ys ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    apply (ih (fun b hb => h b (by simp [hb])) _).trans
    rw [H_append]; apply add_le_of_nonpos_right
    have ha := h a (by simp)
    apply mul_nonpos_of_nonneg_of_nonpos (word op xs).hT
    simp [H]; unfold Low at ha; linarith

def LeftLow (op : A → SpineOp) (r : ℚ) (l : List A) : Prop :=
  ∀ x y, l = x ++ y → H op r y ≤ 1

def RightHigh (op : A → SpineOp) (r : ℚ) (l : List A) : Prop :=
  ∀ x y, l = x ++ y → 1 ≤ H op r x

/-- A minimum cut. Taking the low branch on ties avoids cancellation
of a possibly zero prefix multiplier. -/
theorem rank_cut (op : A → SpineOp) (r : ℚ) (xs : List A) :
    ∃ l w, xs = l ++ w ∧ LeftLow op r l ∧ RightHigh op r w := by
  induction xs with
  | nil =>
    exact ⟨[], [], rfl, by simp [LeftLow, H], by simp [RightHigh, H]⟩
  | cons a xs ih =>
    obtain ⟨l, w, rfl, lo, hi⟩ := ih
    rcases le_total (H op r (a :: l)) 1 with h | h
    · refine ⟨a :: l, w, rfl, ?_, hi⟩
      rintro (_|⟨b,x⟩) y e
      · rw [e] at h; exact h
      · exact lo x y (List.cons.inj e).2
    · refine ⟨[], a :: (l ++ w), rfl, by simp [LeftLow, H], ?_⟩
      intro x y e
      have he : (a :: l) ++ w = x ++ y := e
      rcases List.append_eq_append_iff.mp he with ⟨z, rfl, ew⟩ | ⟨z, el, _⟩
      · rw [H_append]
        exact h.trans (le_add_of_nonneg_right (mul_nonneg (word op _).hT
          (sub_nonneg.mpr (hi z y ew))))
      · cases x with
        | nil => simp [H]
        | cons b x =>
          have hz := lo x z (List.cons.inj el).2
          rw [el, H_append] at h
          exact h.trans (add_le_of_nonpos_right
            (mul_nonpos_of_nonneg_of_nonpos (word op _).hT (sub_nonpos.mpr hz)))

private theorem swap_low {a : A} (ha : Low op r a) (hi : 1 ≤ H op r xs) (ys : List A) :
    (word op (a :: (xs ++ ys))).C ≤ (word op (xs ++ a :: ys)).C := by
  unfold Low at ha; unfold H at hi
  simp only [word_cons, word_append, AffOp.mul_C, SpineOp.toAff_C, SpineOp.toAff_T]
  linarith only [mul_le_mul_of_nonneg_right ha (word op xs).hC,
    mul_le_mul_of_nonneg_right hi (op a).hC]

theorem other_filter (k : A → Bool) (xs : List A) :
    (xs.filter (other k)).filter k = [] := by simp [other, List.filter_filter]

theorem filter_other (k : A → Bool) (xs : List A) :
    (xs.filter k).filter (other k) = [] := by simp [other, List.filter_filter]

theorem filter_twice (k : A → Bool) (xs : List A) :
    (xs.filter k).filter k = xs.filter k := by simp [List.filter_filter]

private theorem extract (op : A → SpineOp) (r : ℚ) (k : A → Bool) (xs : List A)
    (hi : RightHigh op r (xs.filter k)) (low : ∀ a ∈ xs.filter (other k), Low op r a) :
    (word op (xs.filter (other k) ++ xs.filter k)).C ≤ (word op xs).C := by
  generalize he : xs.filter (other k) = u at low ⊢
  induction u generalizing xs with
  | nil =>
    have h : xs.filter k = xs := List.filter_eq_self.mpr fun a ha => by
      simpa [other] using List.filter_eq_nil_iff.mp he a ha
    simp [h]
  | cons a u ih =>
    obtain ⟨l, w, rfl, hl, ha, hw⟩ := List.filter_eq_cons_iff.mp he
    have le : l.filter k = l := List.filter_eq_self.mpr fun x hx => by
      simpa [other] using hl x hx
    have ae : k a = false := by simpa [other] using ha
    have e : (l ++ a :: w).filter k = (l ++ w).filter k := by simp [ae]
    rw [e] at hi ⊢
    have et : (l ++ w).filter (other k) = u := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr hl, hw, List.nil_append]
    have j := ih (l ++ w) hi et (fun x hx => low x (by simp [hx]))
    have hi0 : 1 ≤ H op r l := hi l (w.filter k) (by simp [le])
    refine le_trans ?_ (swap_low (low a (by simp)) hi0 w)
    rw [List.cons_append, word_cons, word_cons, AffOp.mul_C, AffOp.mul_C]
    exact add_le_add_right (mul_le_mul_of_nonneg_left j (op a).hT) _

/-- Move the remaining foreign list up to the cut while preserving its order. -/
theorem align {l w : List A} (h : xs.filter k = l ++ w) (hi : RightHigh op r w)
    (low : ∀ a ∈ xs.filter (other k), Low op r a) :
    ∃ p, p.filter k = l ∧ p.filter (other k) = xs.filter (other k) ∧
      (word op (p ++ w)).C ≤ (word op xs).C := by
  obtain ⟨u, v, rfl, hu, hv⟩ := List.filter_eq_append_iff.mp h
  have hlow : ∀ a ∈ v.filter (other k), Low op r a :=
    fun a ha => low a (by simp [ha])
  subst l w
  refine ⟨u ++ v.filter (other k), by rw [List.filter_append, other_filter, List.append_nil],
    by rw [List.filter_append, filter_twice, List.filter_append], ?_⟩
  rw [List.append_assoc, word_append, word_append op u v, AffOp.mul_C, AffOp.mul_C]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (extract op r k v hi hlow) (word op u).hT) _

end
end JoinOrder.H2.Negative

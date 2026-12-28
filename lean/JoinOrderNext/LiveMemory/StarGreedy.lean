module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two-direction scheduling for memory-capped stars

A step multiplies a *raw* input by `q i`; only the visible endpoint prices
are floored. `w i` is the visible singleton price. `Scan` permits every
minimum affordable choice, including ties. It records a stall explicitly.
-/

namespace JoinOrder.LiveStar

variable {R : Type*} (q w : R → ℚ) (F H x : ℚ)

def finish (xs : List R) : ℚ := x * (xs.map q).prod

def work (q : R → ℚ) (F x : ℚ) : List R → ℚ
  | [] => 0
  | i :: xs => max F (x * q i) + work q F (x * q i) xs

def bill (i : R) : ℚ := max F x + w i + max F (x * q i)

def Fits (q w : R → ℚ) (F H x : ℚ) : List R → Prop
  | [] => True
  | i :: xs => bill q w F x i ≤ H ∧ Fits q w F H (x * q i) xs

@[simp] theorem finish_nil : finish q x [] = x := by simp [finish]

@[simp] theorem finish_cons (i : R) (xs : List R) :
    finish q x (i :: xs) = finish q (x * q i) xs := by simp [finish, mul_assoc]

theorem finish_append (xs ys : List R) :
    finish q x (xs ++ ys) = finish q (finish q x xs) ys := by simp [finish, mul_assoc]

theorem finish_perm {xs ys : List R} (hp : xs.Perm ys) : finish q x xs = finish q x ys :=
  congrArg (x * ·) (hp.map q).prod_eq

theorem work_append (xs ys : List R) :
    work q F x (xs ++ ys) = work q F x xs + work q F (finish q x xs) ys := by
  induction xs generalizing x with
  | nil => simp [work]
  | cons i xs ih => simp only [List.cons_append, work, ih, finish_cons, add_assoc]

theorem fits_append {q w : R → ℚ} {F H x : ℚ} {xs ys : List R} :
    Fits q w F H x (xs ++ ys) ↔ Fits q w F H x xs ∧ Fits q w F H (finish q x xs) ys := by
  induction xs generalizing x with
  | nil => simp [Fits]
  | cons i xs ih => simp only [List.cons_append, Fits, ih, finish_cons, and_assoc]

variable {q w F H x} {y : ℚ} {i j : R} {xs ys : List R}

theorem finish_pos (hq : ∀ i, 0 < q i) (hx : 0 < x) (xs : List R) :
    0 < finish q x xs := by
  induction xs generalizing x with
  | nil => simpa
  | cons i xs ih => rw [finish_cons]; exact ih (mul_pos hx (hq i))

private theorem finish_le (hq : ∀ i, 0 < q i) (hx : 0 < x) (hc : ∀ i ∈ xs, q i ≤ 1) :
    finish q x xs ≤ x := by
  induction xs generalizing x with
  | nil => simp
  | cons i xs ih =>
    rw [finish_cons]
    exact (ih (mul_pos hx (hq i)) (fun k hk => hc k (List.mem_cons_of_mem _ hk))).trans
      (mul_le_of_le_one_right hx.le (hc i List.mem_cons_self))

private theorem bill_mono (hq : ∀ i, 0 < q i) (h : x ≤ y) :
    bill q w F x i ≤ bill q w F y i :=
  add_le_add (add_le_add (max_le_max_left _ h) le_rfl)
    (max_le_max_left _ (mul_le_mul_of_nonneg_right h (hq i).le))

private theorem lower_input (hq : ∀ i, 0 < q i) (h : x ≤ y) (hf : Fits q w F H y xs) :
    Fits q w F H x xs ∧ work q F x xs ≤ work q F y xs := by
  induction xs generalizing x y with
  | nil => exact ⟨trivial, le_rfl⟩
  | cons i xs ih =>
    have hmul := mul_le_mul_of_nonneg_right h (hq i).le
    obtain ⟨hfit, hwork⟩ := ih hmul hf.2
    exact ⟨⟨(bill_mono hq h).trans hf.1, hfit⟩, add_le_add (max_le_max_left _ hmul) hwork⟩

/-- Exchange the two endpoints of a contracting block. The middle becomes cheaper;
the displaced head is still affordable because its input never exceeds `x`. -/
private theorem exchange (hq : ∀ i, 0 < q i) (hx : 0 < x)
    (hc : ∀ k ∈ i :: xs, q k ≤ 1) (hi : bill q w F x i ≤ H) (hij : q i ≤ q j)
    (hf : Fits q w F H x (j :: (xs ++ i :: ys))) :
    Fits q w F H x (i :: (xs ++ j :: ys)) ∧
      work q F x (i :: (xs ++ j :: ys)) ≤ work q F x (j :: (xs ++ i :: ys)) := by
  have hmul := mul_le_mul_of_nonneg_left hij hx.le
  obtain ⟨hmid, _, htail⟩ := fits_append.mp hf.2
  obtain ⟨hfit, hwork⟩ := lower_input hq hmul hmid
  have hlast : finish q (x * q i) xs * q j = finish q (x * q j) xs * q i := by
    unfold finish; ac_rfl
  have hin : finish q (x * q i) xs ≤ x := by rw [← finish_cons]; exact finish_le hq hx hc
  constructor
  · refine ⟨hi, fits_append.mpr ⟨hfit, (bill_mono hq hin).trans hf.1, ?_⟩⟩
    rw [hlast]; exact htail
  · simp only [work, work_append, hlast]
    exact add_le_add (max_le_max_left _ hmul) (add_le_add hwork le_rfl)

/-- One step chooses a minimum multiplier among all currently affordable jobs.
The remaining bag is a list modulo permutation; no sorting or tie convention is assumed. -/
inductive Scan (q w : R → ℚ) (F H : ℚ) : ℚ → List R → Option (List R) → Prop
  | done (x : ℚ) : Scan q w F H x [] (some [])
  | stuck {x : ℚ} {i : R} {xs : List R} (h : ∀ k ∈ i :: xs, H < bill q w F x k) :
      Scan q w F H x (i :: xs) none
  | pick {x : ℚ} {xs : List R} {i : R} {rest : List R} {out : Option (List R)}
      (hp : xs.Perm (i :: rest)) (hi : bill q w F x i ≤ H)
      (hmin : ∀ k ∈ xs, bill q w F x k ≤ H → q i ≤ q k)
      (next : Scan q w F H (x * q i) rest out) :
      Scan q w F H x xs (out.map (i :: ·))

theorem scan_exists (q w : R → ℚ) (F H x : ℚ) (xs : List R) :
    ∃ out, Scan q w F H x xs out := by
  classical
  suffices ∀ n : ℕ, ∀ (x : ℚ) (xs : List R), xs.length = n → ∃ out, Scan q w F H x xs out from
    this _ x xs rfl
  intro n
  induction n with
  | zero =>
    intro x xs he
    obtain rfl := List.length_eq_zero_iff.mp he
    exact ⟨_, .done x⟩
  | succ n ih =>
    intro x xs he
    let A := xs.toFinset.filter fun k => bill q w F x k ≤ H
    have mem (k) : k ∈ A ↔ k ∈ xs ∧ bill q w F x k ≤ H := by simp [A]
    by_cases h : A.Nonempty
    · obtain ⟨i, hi, hmin⟩ := A.exists_min_image q h
      obtain ⟨hin, hfit⟩ := (mem i).mp hi
      have hp := List.perm_cons_erase hin
      obtain ⟨out, hs⟩ := ih (x * q i) (xs.erase i) (by rw [List.length_erase_of_mem hin, he]; rfl)
      exact ⟨_, .pick hp hfit (fun k hk hb => hmin k ((mem k).mpr ⟨hk, hb⟩)) hs⟩
    · have hnone : ∀ k ∈ xs, H < bill q w F x k := fun k hk =>
        lt_of_not_ge fun hb => h ⟨k, (mem k).mpr ⟨hk, hb⟩⟩
      cases xs with
      | nil => simp at he
      | cons i xs => exact ⟨_, .stuck hnone⟩

variable {out : Option (List R)}

theorem Scan.sound (hs : Scan q w F H x xs out) (he : out = some ys) :
    xs.Perm ys ∧ Fits q w F H x ys := by
  induction hs generalizing ys with
  | done => cases he; exact ⟨.refl _, trivial⟩
  | stuck => cases he
  | @pick x xs i rest o hp hi _ _ ih =>
    cases o with
    | none => cases he
    | some zs =>
      cases he
      obtain ⟨hp', hf⟩ := ih rfl
      exact ⟨hp.trans (hp'.cons i), hi, hf⟩

private theorem choose_first (hq : ∀ i, 0 < q i) (hx : 0 < x)
    (hc : ∀ k ∈ xs, q k ≤ 1) (hp : xs.Perm (i :: ys)) (hi : bill q w F x i ≤ H)
    (hmin : ∀ k ∈ xs, bill q w F x k ≤ H → q i ≤ q k)
    {zs : List R} (hpz : xs.Perm zs) (hf : Fits q w F H x zs) :
    ∃ us, ys.Perm us ∧ Fits q w F H (x * q i) us ∧ work q F x (i :: us) ≤ work q F x zs := by
  have hp' := hp.symm.trans hpz
  have hin := hp'.mem_iff.mp List.mem_cons_self
  cases zs with
  | nil => simp at hin
  | cons j zs =>
    rcases List.mem_cons.mp hin with rfl | hin
    · exact ⟨zs, hp'.cons_inv, hf.2, le_rfl⟩
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hin
    have hu : ∀ k ∈ i :: u, q k ≤ 1 := by
      intro k hk
      apply hc k (hpz.mem_iff.mpr (List.mem_cons_of_mem _ ?_))
      rcases List.mem_cons.mp hk with rfl | hk
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ hk
    have hij := hmin j (hpz.mem_iff.mpr List.mem_cons_self) hf.1
    obtain ⟨hs, hw⟩ := exchange hq hx hu hi hij hf
    refine ⟨u ++ j :: v, ?_, hs.2, hw⟩
    exact (hp'.trans ((List.perm_middle.cons j).trans
      ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons i)))).cons_inv

/-- Any feasible competitor forces success, irrespective of how `pick` breaks ties. -/
theorem Scan.dominates (hs : Scan q w F H x xs out)
    (hq : ∀ i, 0 < q i) (hx : 0 < x) (hc : ∀ k ∈ xs, q k ≤ 1)
    (hp : xs.Perm ys) (hf : Fits q w F H x ys) :
    ∃ zs, out = some zs ∧ work q F x zs ≤ work q F x ys := by
  induction hs generalizing ys with
  | done => obtain rfl := hp.symm.eq_nil; exact ⟨[], rfl, le_rfl⟩
  | stuck h =>
    cases ys with
    | nil => have := hp.eq_nil; contradiction
    | cons j ys => exact False.elim ((h j (hp.mem_iff.mpr List.mem_cons_self)).not_ge hf.1)
  | @pick x xs i rest o hrest hi hmin _ ih =>
    obtain ⟨us, hpu, hu, hw⟩ := choose_first hq hx hc hrest hi hmin hp hf
    have hc' : ∀ k ∈ rest, q k ≤ 1 := fun k hk =>
      hc k (hrest.mem_iff.mpr (List.mem_cons_of_mem i hk))
    obtain ⟨zs, rfl, hz⟩ := ih (mul_pos hx (hq i)) hc' hpu hu
    exact ⟨i :: zs, rfl, (add_le_add le_rfl hz).trans hw⟩

/-! ## Separating contractions from expansions -/

private theorem push_expansion (hq : ∀ i, 0 < q i) (hx : 0 < x)
    (hi : 1 ≤ q i) (hc : ∀ k ∈ xs, q k ≤ 1) (hf : Fits q w F H x (i :: (xs ++ ys))) :
    Fits q w F H x (xs ++ i :: ys) ∧
      work q F x (xs ++ i :: ys) ≤ work q F x (i :: (xs ++ ys)) := by
  induction xs generalizing x with
  | nil => exact ⟨hf, le_rfl⟩
  | cons j xs ih =>
    have hj := hc j List.mem_cons_self
    have hjx := mul_le_of_le_one_right hx.le hj
    have hix := le_mul_of_one_le_right hx.le hi
    have hfj := (bill_mono hq hix).trans hf.2.1
    have hfi := (bill_mono hq hjx).trans hf.1
    have ht : Fits q w F H (x * q j * q i) (xs ++ ys) := by
      rw [mul_right_comm]; exact hf.2.2
    obtain ⟨hs, hw⟩ := ih (mul_pos hx (hq j))
      (fun k hk => hc k (List.mem_cons_of_mem _ hk)) ⟨hfi, ht⟩
    refine ⟨⟨hfj, hs⟩, ?_⟩
    rw [work, mul_right_comm x (q j) (q i)] at hw
    exact add_le_add (max_le_max_left _ (hjx.trans hix)) hw

def down (q : R → ℚ) (xs : List R) := xs.filter fun k => decide (q k ≤ 1)
def up (q : R → ℚ) (xs : List R) := xs.filter fun k => !decide (q k ≤ 1)

private theorem down_le (q : R → ℚ) (xs : List R) : ∀ i ∈ down q xs, q i ≤ 1 := by
  simp [down]

private theorem separate (hq : ∀ i, 0 < q i) (hx : 0 < x) (hf : Fits q w F H x xs) :
    Fits q w F H x (down q xs ++ up q xs) ∧
      work q F x (down q xs ++ up q xs) ≤ work q F x xs := by
  induction xs generalizing x with
  | nil => exact ⟨trivial, le_rfl⟩
  | cons i xs ih =>
    obtain ⟨hs, hw⟩ := ih (mul_pos hx (hq i)) hf.2
    have hstep : Fits q w F H x (i :: (down q xs ++ up q xs)) := ⟨hf.1, hs⟩
    have hcost : work q F x (i :: (down q xs ++ up q xs)) ≤ work q F x (i :: xs) :=
      add_le_add le_rfl hw
    by_cases hi : q i ≤ 1
    · simpa [down, up, hi] using And.intro hstep hcost
    · obtain ⟨hs', hw'⟩ := push_expansion hq hx (le_of_not_ge hi) (down_le q xs) hstep
      simpa [down, up, hi] using And.intro hs' (hw'.trans hcost)

/-! ## Reversing expansions -/

def back (q : R → ℚ) (i : R) := (q i)⁻¹

private theorem finish_reverse (hq : ∀ i, 0 < q i) (x : ℚ) (xs : List R) :
    finish (back q) (finish q x xs) xs.reverse = x := by
  induction xs generalizing x with
  | nil => simp
  | cons i xs ih =>
    rw [List.reverse_cons, finish_cons, finish_append, ih, finish_cons, finish_nil, back,
      mul_inv_cancel_right₀ (hq i).ne']

private theorem fits_reverse (hq : ∀ i, 0 < q i) (x : ℚ) (xs : List R) :
    Fits (back q) w F H (finish q x xs) xs.reverse ↔ Fits q w F H x xs := by
  induction xs generalizing x with
  | nil => simp [Fits]
  | cons i xs ih =>
    rw [List.reverse_cons, finish_cons, fits_append, ih, finish_reverse hq]
    simp only [Fits, bill, back, mul_inv_cancel_right₀ (hq i).ne', true_and,
      add_comm, add_left_comm, add_assoc, and_comm]

/-- Only the endpoint prices distinguish the work of the reversed path. -/
private theorem work_reverse (hq : ∀ i, 0 < q i) (F x : ℚ) (xs : List R) :
    work (back q) F (finish q x xs) xs.reverse + max F (finish q x xs) =
      work q F x xs + max F x := by
  induction xs generalizing x with
  | nil => simp [work]
  | cons i xs ih =>
    rw [List.reverse_cons, finish_cons, work_append, finish_reverse hq, work, work, work,
      back, mul_inv_cancel_right₀ (hq i).ne']
    linarith only [ih (x * q i)]

private theorem partition_perm (q : R → ℚ) (xs : List R) :
    (down q xs ++ up q xs).Perm xs := List.filter_append_perm (fun k => decide (q k ≤ 1)) xs

private theorem endpoint (q : R → ℚ) (x : ℚ) {xs a b : List R}
    (ha : (down q xs).Perm a) (hb : (up q xs).Perm b) :
    finish q (finish q x a) b = finish q x xs := by
  rw [← finish_append]
  exact finish_perm q x ((ha.append hb).symm.trans (partition_perm q xs))

def stitch : Option (List R) → Option (List R) → Option (List R)
  | some a, some b => some (a ++ b.reverse)
  | _, _ => none

/-- First test the center price, including the zero-spoke case. Run both
contracting scans from their known endpoints. Either stall means failure. -/
inductive Greedy (q w : R → ℚ) (F H x : ℚ) (xs : List R) : Option (List R) → Prop
  | over (h : H < max F x) : Greedy q w F H x xs none
  | run {a b : Option (List R)} (hx : max F x ≤ H)
      (left : Scan q w F H x (down q xs) a)
      (right : Scan (back q) w F H (finish q x xs) (up q xs) b) :
      Greedy q w F H x xs (stitch a b)

theorem greedy_exists (q w : R → ℚ) (F H x : ℚ) (xs : List R) :
    ∃ out, Greedy q w F H x xs out := by
  rcases lt_or_ge H (max F x) with h | h
  · exact ⟨_, .over h⟩
  obtain ⟨_, hl⟩ := scan_exists q w F H x (down q xs)
  obtain ⟨_, hr⟩ := scan_exists (back q) w F H (finish q x xs) (up q xs)
  exact ⟨_, .run h hl hr⟩

theorem Greedy.sound (hg : Greedy q w F H x xs (some ys)) (hq : ∀ i, 0 < q i) :
    xs.Perm ys ∧ max F x ≤ H ∧ Fits q w F H x ys := by
  generalize he : some ys = out at hg
  cases hg with
  | over => contradiction
  | @run a b h hl hr =>
    rcases a with _ | a <;> rcases b with _ | b <;> cases he
    obtain ⟨ha, hfa⟩ := hl.sound rfl
    obtain ⟨hb, hfb⟩ := hr.sound rfl
    have hb' := hb.trans (List.reverse_perm b).symm
    refine ⟨(partition_perm q xs).symm.trans (ha.append hb'), h, fits_append.mpr ⟨hfa, ?_⟩⟩
    rw [← fits_reverse hq, endpoint q x ha hb', List.reverse_reverse]
    exact hfb

/-- A feasible order forces every run to return an order no more expensive. -/
theorem Greedy.dominates (hg : Greedy q w F H x xs out) (hq : ∀ i, 0 < q i)
    (hx : 0 < x) (hcap : max F x ≤ H) (hp : xs.Perm ys) (hf : Fits q w F H x ys) :
    ∃ zs, out = some zs ∧ work q F x zs ≤ work q F x ys := by
  cases hg with
  | over h => exact (h.not_ge hcap).elim
  | run _ hl hr =>
    obtain ⟨hs, hw⟩ := separate hq hx hf
    obtain ⟨hfa, hfb⟩ := fits_append.mp hs
    have ha : (down q xs).Perm (down q ys) := hp.filter _
    have hb : (up q xs).Perm (up q ys) := hp.filter _
    have hfin := endpoint q x ha hb
    obtain ⟨a, rfl, hwa⟩ := hl.dominates hq hx (down_le q xs) ha hfa
    have hrev := (fits_reverse hq _ _).mpr hfb
    rw [hfin] at hrev
    have hc : ∀ i ∈ up q xs, back q i ≤ 1 := by
      intro i hi
      have hi' : 1 < q i := by simpa [up] using (List.mem_filter.mp hi).2
      exact inv_le_one_of_one_le₀ hi'.le
    obtain ⟨b, rfl, hwb⟩ := hr.dominates (fun i => inv_pos.mpr (hq i)) (finish_pos hq hx xs)
      hc (hb.trans (List.reverse_perm _).symm) hrev
    have ha' := (hl.sound rfl).1
    have hb' := (hr.sound rfl).1.trans (List.reverse_perm b).symm
    have hpivot := finish_perm q x (ha'.symm.trans ha)
    have hfinal := endpoint q x ha hb'
    have h₁ := work_reverse hq F (finish q x (down q ys)) (up q ys)
    have h₂ := work_reverse hq F (finish q x (down q ys)) b.reverse
    rw [hfin] at h₁
    rw [hfinal, List.reverse_reverse] at h₂
    refine ⟨_, rfl, le_trans ?_ hw⟩
    rw [work_append, work_append, hpivot]
    exact add_le_add hwa (by linarith only [h₁, h₂, hwb])

theorem Greedy.failure_iff (hg : Greedy q w F H x xs out) (hq : ∀ i, 0 < q i) (hx : 0 < x) :
    out = none ↔ ¬ ∃ ys, xs.Perm ys ∧ max F x ≤ H ∧ Fits q w F H x ys := by
  constructor
  · rintro rfl ⟨ys, hp, hcap, hf⟩
    obtain ⟨_, he, _⟩ := hg.dominates hq hx hcap hp hf
    contradiction
  · intro hn
    cases out with
    | none => rfl
    | some ys => exact (hn ⟨ys, hg.sound hq⟩).elim

end JoinOrder.LiveStar

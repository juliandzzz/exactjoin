import JoinOrder.Model

/-!
# Signed bottleneck blocks

A block charges its peak but not its starting value. In particular the uncharged
singleton hub need not fit the threshold. Ties in the priority comparison are
harmless: every sorted permutation is at least as good as any other order.
-/

namespace JoinOrder.Bottleneck.Radius

structure Block where
  net : ℤ
  peak : ℤ

/-- Negative nets by increasing peak, then other nets by decreasing excess. -/
def before (a b : Block) : Prop :=
  if a.net < 0 then b.net ≥ 0 ∨ a.peak ≤ b.peak
  else b.net ≥ 0 ∧ b.peak - b.net ≤ a.peak - a.net

instance (a b : Block) : Decidable (before a b) := by unfold before; infer_instance

theorem before_total (a b : Block) : before a b ∨ before b a := by
  unfold before
  split_ifs <;> omega

theorem before_trans {a b c : Block} : before a b → before b c → before a c := by
  unfold before
  split_ifs <;> omega

/-- Interchange without an artificial zero in either maximum. -/
theorem interchange {a b : Block} (h : before a b) :
    max a.peak (a.net + b.peak) ≤ max b.peak (b.net + a.peak) := by
  unfold before at h
  split at h <;> omega

variable {V : Type*} (b : V → Block)

def fits (B : ℤ) : ℤ → List V → Bool
  | _, [] => true
  | z, x :: xs => decide (z + (b x).peak ≤ B) && fits B (z + (b x).net) xs

@[simp] theorem fits_cons {B z : ℤ} {x : V} {xs : List V} :
    fits b B z (x :: xs) = true ↔
    z + (b x).peak ≤ B ∧ fits b B (z + (b x).net) xs = true := by
  simp [fits]

theorem fits_append (B z : ℤ) (xs ys : List V) :
    fits b B z (xs ++ ys) = true ↔ fits b B z xs = true ∧
      fits b B (z + (xs.map fun x => (b x).net).sum) ys = true := by
  induction xs generalizing z with
  | nil => simp [fits]
  | cons x xs ih => simp only [List.cons_append, fits_cons, ih, List.map_cons,
      List.sum_cons, add_assoc, and_assoc]

private theorem bubble {B z : ℤ} {x : V} {ys zs : List V}
    (hx : ∀ y ∈ ys, before (b x) (b y)) (h : fits b B z (ys ++ x :: zs) = true) :
    fits b B z (x :: (ys ++ zs)) = true := by
  induction ys generalizing z with
  | nil => exact h
  | cons y ys ih =>
    obtain ⟨hy, htail⟩ := (fits_cons b).mp h
    have hh := ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)) htail
    obtain ⟨hp, ht⟩ := (fits_cons b).mp hh
    have he := interchange (hx y (by simp))
    simp only [List.cons_append, fits_cons]
    exact ⟨by omega, by omega, by rw [show z + (b x).net + (b y).net =
      z + (b y).net + (b x).net by omega]; exact ht⟩

theorem fits_of_sorted_perm {B z : ℤ} {xs ys : List V}
    (hs : xs.Pairwise fun x y => before (b x) (b y)) (hp : xs.Perm ys)
    (hy : fits b B z ys = true) : fits b B z xs = true := by
  induction xs generalizing ys z with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mp (by simp : x ∈ x :: xs))
    have hp' := (hp.trans List.perm_middle).cons_inv
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have h := bubble b (ys := l) (zs := r) (x := x)
      (fun y hy => hx y (hp'.mem_iff.mpr (List.mem_append_left _ hy))) hy
    exact (fits_cons b).mpr ⟨((fits_cons b).mp h).1, ih hxs hp' ((fits_cons b).mp h).2⟩

def schedule (xs : List V) : List V :=
  xs.mergeSort fun x y => decide (before (b x) (b y))

theorem schedule_perm (xs : List V) : (schedule b xs).Perm xs :=
  List.mergeSort_perm _ _

theorem fits_schedule_iff (B z : ℤ) (xs : List V) :
    fits b B z (schedule b xs) = true ↔ ∃ ys, ys.Perm xs ∧ fits b B z ys = true := by
  refine ⟨fun h => ⟨_, schedule_perm b xs, h⟩, ?_⟩
  rintro ⟨ys, hp, hy⟩
  apply fits_of_sorted_perm b _ ((schedule_perm b xs).trans hp.symm) hy
  let le := fun x y => decide (before (b x) (b y))
  have ht : ∀ x y z, le x y = true → le y z = true → le x z = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => before_trans
  have hc : ∀ x y, (le x y || le y x) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun x y => before_total (b x) (b y)
  simpa only [schedule, le, decide_eq_true_eq] using List.pairwise_mergeSort ht hc xs

end JoinOrder.Bottleneck.Radius

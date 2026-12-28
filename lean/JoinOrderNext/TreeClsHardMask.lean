import JoinOrder.QueryGraph

/-! Support masks for the two finite certificates. -/

namespace JoinOrder.TreeClsHard.FinMask

variable {n : ℕ}

def bit (v : Fin n) : ℕ := 2 ^ v.val

def encode (l : List (Fin n)) : ℕ := l.foldr (fun v m => bit v ||| m) 0

def mask (s : Finset (Fin n)) : ℕ := encode ((List.finRange n).filter (· ∈ s))

theorem test_encode (l : List (Fin n)) (i : ℕ) :
    (encode l).testBit i = true ↔ ∃ v ∈ l, v.val = i := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    change (bit a ||| encode l).testBit i = true ↔ _
    simp [Nat.testBit_or, bit, Nat.testBit_two_pow, ih]

theorem test_mask (s : Finset (Fin n)) (i : ℕ) :
    (mask s).testBit i = true ↔ ∃ v ∈ s, v.val = i := by
  simp [mask, test_encode]

theorem at_mask (s : Finset (Fin n)) (v : Fin n) :
    (mask s).testBit v.val = true ↔ v ∈ s := by
  simp only [test_mask, Fin.val_inj, exists_eq_right]

theorem mask_union (s t : Finset (Fin n)) : mask (s ∪ t) = mask s ||| mask t := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_or, test_mask, or_and_right, exists_or]

theorem mask_singleton (v : Fin n) : mask {v} = bit v := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [test_mask, bit, Nat.testBit_two_pow]

theorem mask_disjoint {s t : Finset (Fin n)} (h : Disjoint s t) : mask s &&& mask t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : (mask s).testBit i = true
  · obtain ⟨v,hv,rfl⟩ := (test_mask s i).mp hi
    have hn := Finset.disjoint_left.mp h hv
    apply Bool.eq_iff_iff.mpr
    simp [at_mask, hn]
  · simp [Bool.eq_false_iff.mpr hi]

section PlanDecision
variable {R : Type} [Fintype R] [DecidableEq R] (p : Problem R) [DecidableRel p.Adj]

local instance (l r : Finset R) : Decidable (HasCrossingEdge p l r) := by
  unfold HasCrossingEdge CrossAdj; infer_instance

private def decNCP : (t : JoinTree R) → Decidable (NoCrossProducts p t)
  | .leaf _ => isTrue trivial
  | .join l r => by
    letI := decNCP l
    letI := decNCP r
    unfold NoCrossProducts; infer_instance

def validDecidable (t : JoinTree R) : Decidable (IsValidPlan p t) := by
  letI := decNCP p t
  unfold IsValidPlan IsFullPlan; infer_instance

end PlanDecision

end JoinOrder.TreeClsHard.FinMask

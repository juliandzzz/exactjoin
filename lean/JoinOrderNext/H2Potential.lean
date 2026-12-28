import JoinOrderNext.H2IKSchedule
import JoinOrderNext.H2Barrier

/-! # The cut potential
For an increasing stream, `potential u r` is the minimum over prefixes of
`T - r*C`. The mandatory update is a clipped affine function. A released
job changes the potential only above its rank, by an exact linear formula.
This is a discrete replacement for continuity of a marked block. -/

namespace JoinOrder.H2.Cutoff
noncomputable section

variable {A : Type*} {a b : Block A} {r s : ℚ} {u : List (Block A)}

def potential : List (Block A) → ℚ → ℚ
  | [], _ => 1
  | a :: u, r => min 1 (a.t * potential u r - r * a.c)

theorem potential_le (u : List (Block A)) (r : ℚ) : potential u r ≤ 1 := by
  cases u with
  | nil => exact le_rfl
  | cons _ _ => exact min_le_left _ _

theorem potential_anti (u : List (Block A)) : Antitone (potential u) := by
  intro s r h
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    exact min_le_min le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left ih a.pos.le)
      (mul_le_mul_of_nonneg_right h a.cost.le))

theorem potential_nn (u : List (Block A)) (hr : r ≤ 0) : 0 < potential u r := by
  induction u with
  | nil => exact zero_lt_one
  | cons a u ih =>
    exact lt_min zero_lt_one (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hr a.cost.le).trans_lt
      (mul_pos a.pos ih)))

theorem high_potential (h : High r u) : potential u r = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [potential, ih h.tail, mul_one, min_eq_left]
    linarith only [le_rank.mp (h a List.mem_cons_self)]

theorem potential_low (h : rank a ≤ r) :
    potential (a :: u) r = a.t * potential u r - r * a.c := by
  rw [potential, min_eq_right]
  linarith only [rank_le.mp h, mul_le_mul_of_nonneg_left (potential_le u r) a.pos.le]

theorem high_iff (h : Ordered u) : High r u ↔ potential u r = 1 := by
  refine ⟨high_potential, ?_⟩
  cases u with
  | nil => simp [High]
  | cons a u =>
    intro he
    have ha : r ≤ rank a := by
      rw [le_rank]
      have hx := min_le_right 1 (a.t * potential u r - r * a.c)
      rw [potential] at he
      linarith only [he, hx, mul_le_mul_of_nonneg_left (potential_le u r) a.pos.le]
    exact High.cons (fun c m => ha.trans (h.high c m)) ha

theorem potential_pool (a : Block A) (u : List (Block A)) (r : ℚ) :
    potential (pool a u) r = min 1 (a.t * potential u r - r * a.c) := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih =>
    rw [pool]
    split
    · rename_i h
      rw [ih]
      simp only [fuse]
      by_cases e : b.t * potential u r - r * b.c ≤ 1
      · rw [potential, min_eq_right e]
        congr 1; ring
      · have hb : r < rank b := by
          rw [lt_rank]
          linarith only [e, mul_le_mul_of_nonneg_left (potential_le u r) b.pos.le]
        rw [potential, min_eq_left (le_of_not_ge e), min_eq_left, min_eq_left]
        · linarith only [lt_rank.mp (hb.trans h)]
        · linarith only [lt_rank.mp (hb.trans h), mul_lt_mul_of_pos_left (not_le.mp e) a.pos]
    · rfl

theorem potential_put (a : Block A) (h : Ordered u) (r : ℚ) :
    potential (put a u) r = if rank a ≤ r then
      a.t * potential u r - r * a.c * potential u (rank a) else potential u r := by
  induction u with
  | nil =>
    rw [put]
    split
    · rename_i ha; rw [potential_low ha]; simp [potential]
    · rename_i ha
      rw [high_potential (High.cons (by simp [High]) (le_of_not_ge ha))]; rfl
  | cons b u ih =>
    rw [put]
    by_cases c : rank b < rank a
    · rw [ite_eq_left c]
      by_cases ha : rank a ≤ r
      · rw [ite_eq_left ha, potential_low (c.le.trans ha), potential_low (c.le.trans ha),
          potential_low c.le, ih h.tail, ite_eq_left ha]
        have he : rank a * a.c = a.t - 1 := div_mul_cancel₀ _ a.cost.ne'
        linarith only [congrArg (fun z => z * r * b.c) he]
      · simp only [potential, ih h.tail, ite_eq_right ha]
    · rw [ite_eq_right c]
      have hh : High (rank a) (b :: u) :=
        High.cons (fun x hx => (not_lt.mp c).trans (h.high _ hx)) (not_lt.mp c)
      rw [high_potential hh]
      split
      · rename_i ha; rw [potential_low ha, mul_one]
      · rename_i ha
        have hh' : High r (b :: u) := fun x hx => (le_of_not_ge ha).trans (hh x hx)
        rw [high_potential (hh'.cons (le_of_not_ge ha)), high_potential hh']

end
end JoinOrder.H2.Cutoff

module

public import JoinOrderNext.SubcubicTTN.Arithmetic
public import JoinOrderNext.SubcubicTTN.Ports

@[expose] public section

/-! Port budgets. A fit witnesses an ordering of the grants; a descending
ordering is sufficient but we never need to sort or to choose tie-breakers. -/

namespace JoinOrder.SubcubicTTN

open Multiset

inductive Fits (d : ℕ) : ℕ → Multiset ℕ → Prop
  | empty {w} : Fits d w 0
  | cons {w x m} : x ≤ grant d w → Fits d (w-d) m → Fits d w (x ::ₘ m)

variable {d w v x : ℕ} {m n : Multiset ℕ}

theorem Fits.transport (h : Fits d w m)
    (hg : ∀ i < m.card, grant d (w-d*i) ≤ grant d (v-d*i)) : Fits d v m := by
  induction h generalizing v with
  | empty => exact .empty
  | @cons w x m hx _ ih =>
    refine .cons (hx.trans ?_) (ih ?_)
    · simpa using hg 0 (by simp)
    · intro i hi
      simpa only [Nat.mul_succ, Nat.sub_sub, Nat.add_comm d (d*i)] using
        hg (i+1) (by simpa using hi)

theorem Fits.mono (hd : 2 ≤ d) (h : Fits d w m) (hw : w ≤ v) : Fits d v m :=
  h.transport fun _ _ => grant_mono hd (Nat.sub_le_sub_right hw _)

theorem Fits.bound (hd : 2 ≤ d) (h : Fits d w m) (hx : x ∈ m) : x ≤ grant d w := by
  induction h with
  | empty => simp at hx
  | cons hy _ ih =>
    rcases mem_cons.mp hx with rfl | hx
    · exact hy
    · exact (ih hx).trans (grant_mono hd (Nat.sub_le ..))

theorem Fits.zero (h : Fits d w m) : Fits d w (0 ::ₘ m) := by
  induction h with
  | empty => exact .cons (Nat.zero_le _) .empty
  | cons hx _ ih => rw [cons_swap]; exact .cons hx ih

theorem Fits.restrict (hd : 2 ≤ d) (h : Fits d w (m+n)) : Fits d w m := by
  generalize he : m+n = a at h
  induction h generalizing m n with
  | empty =>
    have := congrArg Multiset.card he
    simp at this
    rw [this.1]; exact .empty
  | cons hx _ ih =>
    rcases split_cons he.symm with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · exact .cons hx (ih rfl)
    · exact Fits.mono hd (ih rfl) (Nat.sub_le ..)

/-- The first slot occupied by the second piece (or the next empty slot).
Compress its ranks into that slot. Subsequent first-piece ranks can only
move earlier, never to a smaller grant. -/
theorem Fits.compress (hd : 2 ≤ d) (h : Fits d w (m+n)) :
    ∃ i ≤ m.card, Fits d (w-d*i) n ∧
      ∀ x ≤ grant d (w-d*i), Fits d w (x ::ₘ m) := by
  generalize he : m+n = a at h
  induction h generalizing m n with
  | empty =>
    have := congrArg Multiset.card he
    simp at this
    rw [this.1, this.2]
    exact ⟨0, Nat.zero_le _, .empty, fun _ hx => .cons (by simpa using hx) .empty⟩
  | @cons w x a hx ha ih =>
    rcases split_cons he.symm with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · obtain ⟨i, hi, hn, hh⟩ := ih (m := s) (n := n) rfl
      refine ⟨i+1, by simpa using hi, ?_⟩
      rw [Nat.mul_succ, Nat.add_comm (d*i), ← Nat.sub_sub]
      refine ⟨hn, fun y hy => ?_⟩
      rw [cons_swap]; exact .cons hx (hh y hy)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [Nat.mul_zero, Nat.sub_zero]
      refine ⟨.cons hx ?_, fun _ hy => .cons hy (ha.restrict hd)⟩
      rw [add_comm] at ha
      exact ha.restrict hd

end JoinOrder.SubcubicTTN

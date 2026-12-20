module

public import JoinOrderNext.SubcubicTTN.Model
public import JoinOrderNext.SubcubicTTN.Arithmetic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Register schedules for full directed limbs

A rank-zero chain may be a single tip. At positive rank the register
schedule realizes an exact peak, not just an upper bound.
-/

namespace JoinOrder.SubcubicTTN

private def Scheduled (d : ℕ) (t : Limb) : ℕ → Prop
  | 0 => ∃ p, Plan d t p ∧ p ≤ d ^ 2 + 2 * d
  | r + 1 => Plan d t (L d + d * r)

variable {d p q a b : ℕ} {s t : Limb}

-- A two-port result and the entire chain schedule fit under the first fork bill.
private theorem chain_space (hd : 2 ≤ d) : d ^ 2 + (d ^ 2 + 2 * d) ≤ L d := by
  unfold L
  nlinarith [Nat.mul_le_mul_right (d ^ 2) hd, Nat.mul_le_mul_right d hd]

private theorem path_plan (ht : t.holes = 0) (hp : Plan d t p) :
    Plan d (.path t) (max (d ^ 2 + 2 * d) p) := by
  have bill : merge d 1 0 (d ^ 2) p = max (d ^ 2 + 2 * d) p := by
    simp only [merge, peak, Nat.reduceAdd, pow_one]
    omega
  simpa only [Ctx.fill, Limb.holes, ht, bill] using
    Plan.join (c := .path .here) .path hp

/-- Attaching a complete limb to either child socket leaves two open bonds. -/
theorem Plan.fuse (hp : Plan d s p) (hs : s.holes = 0) :
    Plan d (.fork s .hole) (max (L d) p) ∧ Plan d (.fork .hole s) (max (L d) p) := by
  have bill : merge d 2 0 (d ^ 3) p = max (L d) p := by
    simp only [merge, peak, L, Nat.reduceAdd, pow_one]
    omega
  constructor
  · simpa only [Ctx.fill, Limb.holes, hs, Nat.reduceAdd, bill] using
      Plan.join (c := .left .here .hole) .fork hp
  · simpa only [Ctx.fill, Limb.holes, hs, Nat.reduceAdd, bill] using
      Plan.join (c := .right .hole .here) .fork hp

-- Fuse s with the cubic vertex, then attach t. Both socket orientations
-- give the same cost, without assuming that Plan is invariant under swaps.
private theorem fork_plans {r : ℕ} (hs : s.holes = 0) (ht : t.holes = 0)
    (hp : Plan d s p) (hq : Plan d t q)
    (bill : merge d 1 0 (max (L d) p) q = L d + d * r) :
    Scheduled d (.fork s t) (r + 1) ∧ Scheduled d (.fork t s) (r + 1) := by
  obtain ⟨hl, hr⟩ := hp.fuse hs
  constructor
  · simpa only [Scheduled, Ctx.fill, Limb.holes, hs, ht, Nat.reduceAdd, bill] using
      Plan.join (c := .right s .here) hl hq
  · simpa only [Scheduled, Ctx.fill, Limb.holes, hs, ht, Nat.reduceAdd, bill] using
      Plan.join (c := .left .here s) hr hq

private theorem fork_ordered (hd : 2 ≤ d) (hs : s.holes = 0) (ht : t.holes = 0)
    (ha : Scheduled d s a) (hb : Scheduled d t b) (h : b ≤ a) :
    Scheduled d (.fork s t) (reg a b) ∧ Scheduled d (.fork t s) (reg a b) := by
  have space := chain_space hd
  cases b with
  | zero =>
    -- Hold the fused higher-rank side (size d²) while walking the chain.
    obtain ⟨q, hq, hsmall⟩ := hb
    have close (p : ℕ) : merge d 1 0 (max (L d) p) q = max (L d) p := by
      simp only [merge, peak, Nat.reduceAdd, pow_one]
      omega
    cases a with
    | zero =>
      obtain ⟨p, hp, hsmall'⟩ := ha
      exact fork_plans (r := 0) hs ht hp hq (by rw [close]; omega)
    | succ a =>
      rw [show reg (a + 1) 0 = a + 1 by simp [reg]]
      exact fork_plans hs ht ha hq (by rw [close, max_eq_right (Nat.le_add_right _ _)])
  | succ b =>
    -- Hold the higher-rank result (size d) across the lower-rank fusion.
    cases a with
    | zero => omega
    | succ a =>
      have rank : reg (a + 1) (b + 1) = max a (b + 1) + 1 := by
        unfold reg
        split <;> omega
      rw [rank]
      refine (fork_plans ht hs hb ha ?_).symm
      have mono : Monotone (d * ·) := fun _ _ hle => Nat.mul_le_mul_left d hle
      have hmul : d * b ≤ d * a := mono (show b ≤ a by omega)
      have hsq : d ≤ d ^ 2 := by nlinarith
      rw [max_eq_right (Nat.le_add_right _ _), mono.map_max, Nat.mul_succ]
      simp only [merge, peak, Nat.reduceAdd, pow_one]
      omega

private theorem scheduled (hd : 2 ≤ d) (ht : t.holes = 0) : Scheduled d t t.rank := by
  induction t with
  | hole => simp [Limb.holes] at ht
  | tip => exact ⟨d, .tip, by omega⟩
  | path t ih =>
    change t.holes = 0 at ht
    change Scheduled d (.path t) t.rank
    specialize ih ht
    generalize t.rank = r at ih ⊢
    cases r with
    | zero =>
      obtain ⟨p, hp, hsmall⟩ := ih
      exact ⟨_, path_plan ht hp, by omega⟩
    | succ r =>
      have space := chain_space hd
      simpa only [Scheduled, max_eq_right (show d ^ 2 + 2 * d ≤ L d + d * r by omega)] using
        path_plan ht ih
  | fork s t ihLeft ihRight =>
    simp only [Limb.holes, Nat.add_eq_zero_iff] at ht
    rcases le_total t.rank s.rank with h | h
    · exact (fork_ordered hd ht.1 ht.2 (ihLeft ht.1) (ihRight ht.2) h).1
    · rw [Limb.rank, reg_comm]
      exact (fork_ordered hd ht.2 ht.1 (ihRight ht.2) (ihLeft ht.1) h).2

/-- The register schedule attains this peak on every full limb containing a fork. -/
theorem register_schedule {d : ℕ} (hd : 2 ≤ d) {t : Limb} (ht : t.holes = 0)
    (hr : 0 < t.rank) : Plan d t (L d + d * (t.rank - 1)) := by
  have h := scheduled hd ht
  generalize t.rank = r at hr h ⊢
  cases r with
  | zero => omega
  | succ r => exact h

end JoinOrder.SubcubicTTN

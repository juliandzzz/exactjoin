module

public import JoinOrderNext.SubcubicTTN.Complete
public import JoinOrderNext.SubcubicTTN.Schedule
public import JoinOrderNext.SubcubicTTN.Offsets

@[expose] public section

/-!
# Coalescing the right spine of a complete binary limb

Before opening the bottom fork, contract the side limbs of a length-`d`
spine into one two-port result. A temporary three-port result lets us
suspend only one size-`d` object per preceding level of the spine.
-/

namespace JoinOrder.SubcubicTTN

variable {d k n j p q cap : ℕ}

-- A complete limb of height k+n with the rightmost height-k limb removed.
private def spine (k : ℕ) : ℕ → Ctx
  | 0 => .here
  | n + 1 => .right (complete (k + n)) (spine k n)

private theorem spine_holes (k n : ℕ) : ((spine k n).fill .hole).holes = 1 := by
  induction n <;> simp [spine, Ctx.fill, Limb.holes, *]

private theorem spine_full (k n : ℕ) : (spine k n).fill (complete k) = complete (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spine, Ctx.fill, ih, Nat.add_succ, complete]

private theorem spine_extend (k n : ℕ) :
    (spine (k + 1) n).fill (.fork (complete k) .hole) = (spine k (n + 1)).fill .hole := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_rhs => rw [spine, Ctx.fill]
    rw [spine, Ctx.fill, ih, show k + 1 + n = k + (n + 1) by omega]

-- Attach the suffix to the cubic vertex before joining its waiting left side.
private theorem prepend {s : Limb} (hs : s.holes = 1) (hq : Plan d s q)
    (hp : Plan d (complete k) p) :
    Plan d (.fork (complete k) s) (merge d 2 0 (max (d ^ 3 + d ^ 2 + d ^ 3) q) p) := by
  have bill : merge d 2 1 (d ^ 3) q = max (d ^ 3 + d ^ 2 + d ^ 3) q := by
    simp only [merge, peak, Nat.reduceAdd]
    omega
  have tmp := Plan.join (c := .right .hole .here) .fork hq
  simpa only [Ctx.fill, Limb.holes, hs, complete_holes, Nat.reduceAdd, bill] using
    Plan.join (c := .left .here s) tmp hp

-- The suffix has n+1 levels; j already computed side limbs are suspended
-- above it. Prepending one level releases one of these size-d results.
private theorem spine_plan (space : d ^ 3 + d ^ 2 + d ^ 3 + d * (d - 1) ≤ cap)
    (side : ∀ n j : ℕ, n + 1 + j = d →
      ∃ p, Plan d (complete (k + n)) p ∧ p + d * j ≤ cap)
    (levels : n + 1 + j = d) :
    ∃ p, Plan d ((spine k (n + 1)).fill .hole) p ∧ p + d * j ≤ cap := by
  have cube := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) d
  induction n generalizing j with
  | zero =>
    obtain ⟨p, hp, hpeak⟩ := side 0 j levels
    have held := Nat.mul_le_mul_left d (show j ≤ d - 1 by omega)
    refine ⟨_, (hp.fuse (complete_holes _)).1, ?_⟩
    unfold L
    omega
  | succ n ih =>
    obtain ⟨p, hp, hpeak⟩ := side (n + 1) j levels
    obtain ⟨q, hq, suffix⟩ := ih (j := j + 1) (by omega)
    have held := Nat.mul_le_mul_left d (show j + 1 ≤ d - 1 by omega)
    rw [Nat.mul_succ] at held suffix
    refine ⟨_, prepend (spine_holes _ _) hq hp, ?_⟩
    simp only [merge, peak, Nat.reduceAdd, pow_one]
    omega

-- Keep the spine while computing the bottom left arm, then keep the
-- extended spine while computing the other copy of the bottom subtree.
private theorem finish_spine (hd : 2 ≤ d) (space : L d + d ^ 2 ≤ cap)
    (hp : Plan d ((spine (k + 1) d).fill .hole) p) (hpeak : p ≤ cap)
    (hq : Plan d (complete k) q) (hbase : q + d ^ 2 ≤ cap) :
    ∃ r, Plan d (complete (k + (d + 1))) r ∧ r ≤ cap := by
  have ext := Plan.join (c := spine (k + 1) d) hp (hq.fuse (complete_holes _)).1
  simp only [spine_extend, spine_holes, Limb.holes, complete_holes, Nat.zero_add] at ext
  have done := Plan.join (c := spine k (d + 1)) ext hq
  rw [spine_full, spine_holes, complete_holes] at done
  refine ⟨_, done, ?_⟩
  have bill : 3 * d ^ 2 ≤ L d := by
    unfold L
    nlinarith [Nat.mul_le_mul_right (d ^ 2) hd]
  have sq := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
  have held : merge d 1 1 p (max (L d) q) ≤ cap := by
    simp only [merge, peak, Nat.reduceAdd]
    omega
  generalize merge d 1 1 p (max (L d) q) = u at held ⊢
  simp only [merge, peak, Nat.reduceAdd, pow_one]
  omega

private theorem spine_space {h : ℕ} (hd : 2 ≤ d) (hh : d ^ 2 + d ≤ h) :
    d ^ 3 + d ^ 2 + d ^ 3 + d * (d - 1) ≤ L d + d * threshold d h := by
  have hw := threshold_large hd hh
  have hm := Nat.mul_le_mul_left d (show b d + (d - 1) ≤ threshold d h by omega)
  rw [Nat.mul_add, b, Nat.mul_sub, Nat.mul_one, ← pow_succ' d 2] at hm
  simp only [Nat.reduceAdd] at hm
  unfold L
  omega

/-- Complete binary limbs have plans within the rank-envelope budget. Below
the first jump the register schedule suffices; afterwards we coalesce a length-`d` spine. -/
theorem coalescing {d h : ℕ} (hd : 2 ≤ d) :
    ∃ p, Plan d (complete h) p ∧ p ≤ L d + d * threshold d h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases hz : h = 0
    · subst h
      exact ⟨d, .tip, by unfold L; omega⟩
    by_cases small : h < d ^ 2 + d
    · have hp := register_schedule hd (complete_holes h) (by rw [complete_rank]; omega)
      rw [complete_rank] at hp
      rw [threshold_small hd small]
      exact ⟨_, hp, le_rfl⟩
    have hh := le_of_not_gt small
    let k := h - d - 1
    have height : k + (d + 1) = h := by
      have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
      omega
    have side (n j : ℕ) (levels : n + 1 + j = d) :
        ∃ p, Plan d (complete (k + 1 + n)) p ∧ p + d * j ≤ L d + d * threshold d h := by
      obtain ⟨p, hp, cost⟩ := ih (k + 1 + n) (by omega)
      have off := threshold_offset hd hh (show j + 1 ≤ d by omega)
      rw [show h - (j + 1) = k + 1 + n by omega, Nat.add_sub_cancel] at off
      have held := Nat.mul_le_mul_left d off
      rw [Nat.mul_add] at held
      exact ⟨p, hp, by omega⟩
    obtain ⟨p, hp, hpeak⟩ :=
      spine_plan (n := d - 1) (j := 0) (spine_space hd hh) side (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hp
    obtain ⟨q, hq, hbase⟩ := ih k (by omega)
    have drop := Nat.mul_le_mul_left d (threshold_drop hd hh)
    rw [Nat.mul_add, ← pow_two] at drop
    change d * threshold d k + d ^ 2 ≤ d * threshold d h at drop
    have finish := finish_spine hd (cap := L d + d * threshold d h) (by omega)
      hp (by omega) hq (by omega)
    rwa [height] at finish

end JoinOrder.SubcubicTTN

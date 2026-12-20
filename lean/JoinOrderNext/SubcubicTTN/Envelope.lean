module

public import JoinOrderNext.SubcubicTTN.Extension
public import JoinOrderNext.SubcubicTTN.Roots
public import JoinOrderNext.SubcubicTTN.Schedule
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact peak of leaf-root schedules and the lower envelope for all plans. -/

namespace JoinOrder.SubcubicTTN.Closed

variable {G : Closed} {d W w p q : ℕ} {s t : Limb}

/-- The directed register schedule followed by the closing leaf join. -/
theorem root_schedule (hd : 2 ≤ d) (h : G.Root s) :
    G.Achieves d (L d + d*(s.rank-1)) := by
  obtain ⟨hs, hr⟩ := G.root_spec h
  refine ⟨.tip, s, d, _, h, .tip, register_schedule hd hs hr, ?_⟩
  have := close_bill hd
  unfold peak; omega

/-- Peak of the best register schedule over all leaf roots. -/
noncomputable def best (G : Closed) (d : ℕ) := L d + d*(G.minRank-1)

theorem best_achieved (G : Closed) (hd : 2 ≤ d) : G.Achieves d (G.best d) := by
  obtain ⟨s, hs, he⟩ := G.minRank_spec
  simpa only [best, he] using root_schedule hd hs

theorem best_le (h : G.Root s) : G.best d ≤ L d + d*(s.rank-1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.sub_le_sub_right (G.minRank_le h) 1)) _

theorem Achieves.base (h : G.Achieves d W) (hd : 2 ≤ d) : L d ≤ W := by
  obtain ⟨s, t, p, q, he, hs, ht, rfl⟩ := h
  have hh := he.holes
  rw [G.fullLeft, G.fullRight] at hh
  have hb := he.branch.mp G.branch
  by_contra! hcheap
  unfold peak at hcheap
  have := hs.path_of_cheap hd (by omega) (by omega)
  have := ht.path_of_cheap hd (by omega) (by omega)
  omega

private theorem cap_rank (hd : 2 ≤ d) (he : Same G.left G.right s t)
    (hs : Plan d s p) (ht : Plan d t q) (hp : p < L d + d*(w+1))
    (hq : d+q < L d + d*(w+1)) : G.minRank ≤ K d w := by
  have hh := he.holes
  rw [G.fullLeft, G.fullRight] at hh
  have ht₀ : t.holes = 0 := by omega
  have ha := hs.extension hd hp (Limb.eval (by omega : s.holes = 0)) .empty
  have hb : t.rank < K d w := by
    cases w with
    | zero =>
      rw [Nat.mul_one] at hq
      rw [ht.path_of_cheap hd ht₀ (by omega)]
      exact K_pos hd
    | succ v =>
      rw [Nat.mul_succ d (v+1)] at hq
      have hq₀ : q < L d + d*(v+1) := by omega
      exact lt_of_le_of_lt (ht.extension hd hq₀ (Limb.eval ht₀) .empty) (K_step hd)
  obtain ⟨u, hu⟩ := exists_side ht₀ s
  exact (G.minRank_le (he.trans (Same.swap.trans hu.cut))).trans (hu.carry hb ha)

/-- Every last cut yields a leaf root within the rank budget. -/
theorem Achieves.rank (h : G.Achieves d W) (hd : 2 ≤ d) (hw : W < L d + d*(w+1)) :
    G.minRank ≤ K d w := by
  obtain ⟨s, t, p, q, he, hs, ht, rfl⟩ := h
  unfold peak at hw
  rcases min_lt_iff.mp (max_lt_iff.mp hw).2 with hl | hr
  · exact cap_rank hd he hs ht (max_lt_iff.mp hl).1 (max_lt_iff.mp hl).2
  · exact cap_rank hd (he.trans .swap) ht hs (max_lt_iff.mp hr).1 (max_lt_iff.mp hr).2

/-- Sharp lower envelope, without any restriction on the contraction order. -/
theorem Achieves.lower (h : G.Achieves d W) (hd : 2 ≤ d) :
    L d + d * threshold d G.minRank ≤ W := by
  have hb := h.base hd
  by_contra! hw
  cases he : threshold d G.minRank with
  | zero => rw [he, Nat.mul_zero] at hw; omega
  | succ v =>
    rw [he] at hw
    have := (threshold_le_iff hd).mpr (h.rank hd hw)
    omega

variable (G)

open Classical in
noncomputable def optimum (hd : 2 ≤ d) : ℕ :=
  Nat.find (show ∃ W, G.Achieves d W from ⟨_, G.best_achieved hd⟩)

theorem optimum_achieved (hd : 2 ≤ d) : G.Achieves d (G.optimum hd) := by
  classical
  exact Nat.find_spec (show ∃ W, G.Achieves d W from ⟨_, G.best_achieved hd⟩)

theorem optimum_le (hd : 2 ≤ d) (h : G.Achieves d W) : G.optimum hd ≤ W := by
  classical
  exact Nat.find_min' (show ∃ W, G.Achieves d W from ⟨_, G.best_achieved hd⟩) h

theorem envelope (hd : 2 ≤ d) :
    L d + d * threshold d G.minRank ≤ G.optimum hd ∧
      G.optimum hd ≤ G.best d ∧ G.best d = L d + d*(G.minRank-1) :=
  ⟨(G.optimum_achieved hd).lower hd, G.optimum_le hd (G.best_achieved hd), rfl⟩

theorem exact_small (hd : 2 ≤ d) (h : G.minRank < d^2+d) : G.optimum hd = G.best d := by
  obtain ⟨hl, hu, he⟩ := G.envelope hd
  rw [threshold_small hd h, ← he] at hl
  exact le_antisymm hu hl

theorem optimum_pos (hd : 2 ≤ d) : 0 < G.optimum hd := by
  have := (G.optimum_achieved hd).base hd
  unfold L at this; omega

theorem ratio (hd : 2 ≤ d) :
    (G.best d : ℚ) / G.optimum hd ≤ 1 + 1 / (d : ℚ) ∧ (1 : ℚ) + 1/d ≤ 3/2 := by
  have h₁ : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have h₂ : 0 < (G.optimum hd : ℚ) := by exact_mod_cast G.optimum_pos hd
  have h₃ : d * G.best d ≤ (d+1) * G.optimum hd :=
    (ratio_bound hd).trans (Nat.mul_le_mul_left _ (G.envelope hd).1)
  constructor
  · field_simp
    rw [Nat.mul_comm d, Nat.mul_comm (d+1)] at h₃
    exact_mod_cast h₃
  · field_simp
    linarith [(show (2 : ℚ) ≤ d by exact_mod_cast hd)]

end JoinOrder.SubcubicTTN.Closed

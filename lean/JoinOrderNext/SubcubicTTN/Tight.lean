module

public import JoinOrderNext.SubcubicTTN.Coalescing
public import JoinOrderNext.SubcubicTTN.Tripod
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! Every positive rank attains the envelope. The supremum over closed
trees at fixed bond dimension is exactly 1+1/d, already on tripods. -/

namespace JoinOrder.SubcubicTTN

variable {d : ℕ}

theorem tripod_optimum (hd : 2 ≤ d) (h : ℕ) :
    (tripod h).optimum hd = L d + d*threshold d (h+1) := by
  have hl := ((tripod h).envelope hd).1
  rw [tripod_rank] at hl
  refine le_antisymm ?_ hl
  by_cases hh : h+1 < d^2+d
  · rw [(tripod h).exact_small hd (by simpa using hh), Closed.best, tripod_rank,
        threshold_small hd hh]
  cases h with
  | zero => omega
  | succ h =>
    have h₃ : 3 ≤ h+2 := by
      have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
      omega
    obtain ⟨p, hp, h₁⟩ := coalescing (h := h+2) hd
    obtain ⟨q, hq, h₂⟩ := coalescing (h := h) hd
    have hs := Nat.mul_le_mul_left d (threshold_two hd h₃)
    rw [Nat.add_sub_cancel, Nat.mul_succ] at hs
    obtain ⟨w, hw, hw₁⟩ := tripod_close hp hq (by omega) h₁ (by omega) hd
    exact ((tripod (h+1)).optimum_le hd hw₁).trans hw

private theorem block_threshold (hd : 2 ≤ d) (n : ℕ) :
    threshold d (b d + d*n + n + 1) = b d + d*n := by
  let w := b d + d*n
  have he : b d + d*n + n + 1 = K d w := by
    have hq : (w + 1 - b d) / d = n := by
      rw [show w + 1 - b d = 1 + d*n by unfold w; omega,
        Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt (by omega)]
      omega
    rw [K, hq]; unfold w; omega
  rw [he]
  have hK : StrictMono (K d) := strictMono_nat_of_lt_succ fun _ => K_step hd
  exact le_antisymm ((threshold_le_iff hd).mpr le_rfl)
    (hK.le_iff_le.mp ((threshold_le_iff hd).mp le_rfl))

/-- Any strictly smaller proposed factor is beaten by some complete tripod. -/
theorem beat_factor (hd : 2 ≤ d) {q : ℚ} (hq : q < 1 + 1/(d : ℚ)) :
    ∃ h, q < ((tripod h).best d : ℚ) / (tripod h).optimum hd := by
  have hd₀ : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  let A : ℚ := L d + (d : ℚ)*b d
  let slope : ℚ := d * (d+1-q*d)
  have hs : 0 < slope := by
    apply mul_pos hd₀
    field_simp at hq
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-1)*A / slope)
  rw [div_lt_iff₀ hs] at hn
  refine ⟨b d + d*n + n, (lt_div_iff₀ ?_).mpr ?_⟩
  · exact_mod_cast (tripod _).optimum_pos hd
  · rw [tripod_optimum hd, block_threshold hd, Closed.best, tripod_rank, Nat.add_sub_cancel]
    push_cast
    unfold A slope at hn
    linarith

/-- Sharp approximation factor as a least upper bound over actual trees. -/
theorem sharp_ratio (hd : 2 ≤ d) :
    IsLUB {x : ℚ | ∃ G : Closed, x = (G.best d : ℚ) / G.optimum hd} (1 + 1/(d : ℚ)) := by
  constructor
  · rintro x ⟨G, rfl⟩; exact (G.ratio hd).1
  · intro q hq
    by_contra! h
    obtain ⟨i, hi⟩ := beat_factor hd h
    exact (not_le_of_gt hi) (hq ⟨tripod i, rfl⟩)

end JoinOrder.SubcubicTTN

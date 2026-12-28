module

public import JoinOrderNext.SubcubicTTN.Envelope

@[expose] public section

/-! Size obstruction for register rank. An incoming rank k can be carried
to a leaf unless some fork has three incident limbs of rank at least k. -/

namespace JoinOrder.SubcubicTTN

variable {s t : Limb} {k d : ℕ}

theorem Limb.rank_size (hs : s.holes = 0) : 2^(s.rank+1) ≤ s.nodes + 1 := by
  induction s with
  | hole => cases hs
  | tip => exact le_rfl
  | path _ ih => exact (ih hs).trans (Nat.le_succ _)
  | fork a b iha ihb =>
    simp only [holes, Nat.add_eq_zero_iff] at hs
    specialize iha hs.1; specialize ihb hs.2
    rw [rank, nodes, reg]
    split
    · rename_i he
      rw [he] at iha ⊢
      rw [pow_succ _ (b.rank+1)]
      omega
    · rcases le_total a.rank b.rank with hab | hba
      · rw [max_eq_right hab]; omega
      · rw [max_eq_left hba]; omega

/-- Find a downward message of rank k inside any higher-rank limb. -/
private theorem find_message (hr : k ≤ s.rank) (t : Limb) :
    ∃ a b, Same s t a b ∧ a.rank = k := by
  induction s generalizing t with
  | hole | tip =>
    exact ⟨_, _, .refl, le_antisymm (Nat.zero_le _) hr⟩
  | path s ih =>
    obtain ⟨a, b, he, hk⟩ := ih hr (.path t)
    exact ⟨a, b, Same.path.trans he, hk⟩
  | fork a b iha ihb =>
    by_cases h : (Limb.fork a b).rank = k
    · exact ⟨_, _, .refl, h⟩
    by_cases ha : k ≤ a.rank
    · obtain ⟨x, y, he, hk⟩ := iha ha (.fork b t)
      exact ⟨x, y, Same.fork.trans he, hk⟩
    have hb : k ≤ b.rank := by
      rw [Limb.rank, reg] at hr h; split at hr <;> split at h <;> omega
    obtain ⟨x, y, he, hk⟩ := ihb hb (.fork t a)
    exact ⟨x, y, Same.fork.trans (Same.swap.trans (Same.fork.trans he)), hk⟩

private theorem carry_or_large (hs : s.holes = 0) (ht : t.holes = 0) (hr : t.rank = k)
    (small : s.nodes + t.nodes + 2 < 3*2^(k+1)) : ∃ u, Side s t u ∧ u.rank = k := by
  induction s generalizing t with
  | hole => cases hs
  | tip => exact ⟨t, rfl, hr⟩
  | path a ih =>
    apply ih hs (t := .path t) ht hr
    simp only [Limb.nodes] at *; omega
  | fork a b iha ihb =>
    simp only [Limb.holes, Nat.add_eq_zero_iff] at hs
    rw [Limb.nodes] at small
    by_cases hb : b.rank < k
    · have he : (Limb.fork b t).rank = k := by rw [Limb.rank, reg]; split <;> omega
      obtain ⟨u, hu, hk⟩ := iha hs.1 (t := .fork b t) (by simp [Limb.holes, hs.2, ht])
        he (by rw [Limb.nodes]; omega)
      exact ⟨u, Or.inl hu, hk⟩
    by_cases ha : a.rank < k
    · have he : (Limb.fork t a).rank = k := by rw [Limb.rank, reg]; split <;> omega
      obtain ⟨u, hu, hk⟩ := ihb hs.2 (t := .fork t a) (by simp [Limb.holes, hs.1, ht])
        he (by rw [Limb.nodes]; omega)
      exact ⟨u, Or.inr hu, hk⟩
    have bound (z : Limb) (hz : z.holes = 0) (h : k ≤ z.rank) : 2^(k+1) ≤ z.nodes + 1 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h)).trans (Limb.rank_size hz)
    have := bound a hs.1 (by omega)
    have := bound b hs.2 (by omega)
    have := bound t ht hr.ge
    omega

theorem Closed.rank_size (G : Closed) : 3*2^G.minRank ≤ G.nodes + 2 := by
  obtain ⟨s, hs, hr⟩ := G.minRank_spec
  have := G.minRank_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show G.minRank ≠ 0 by omega)
  rw [hk] at hr ⊢
  obtain ⟨a, b, he, ha⟩ := find_message (show k ≤ s.rank by omega) .tip
  have he₁ := Same.trans hs (Same.swap.trans he)
  have hh := he₁.holes
  rw [G.fullLeft, G.fullRight] at hh
  by_contra! hsmall
  rw [Closed.nodes, he₁.nodes, Nat.add_comm a.nodes] at hsmall
  obtain ⟨u, hu, hu₁⟩ := carry_or_large (by omega : b.holes = 0) (by omega) ha hsmall
  have := G.minRank_le (he₁.trans (Same.swap.trans hu.cut))
  omega

/-- No dimension d ≥ 2 has a smaller counterexample than T₅. -/
theorem Closed.exact_below_190 (G : Closed) (hd : 2 ≤ d) (hn : G.nodes < 190) :
    G.optimum hd = G.best d := by
  apply G.exact_small hd
  by_contra! h
  have h₆ : 6 ≤ G.minRank := by nlinarith
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h₆
  have := G.rank_size
  norm_num at hh
  omega

end JoinOrder.SubcubicTTN

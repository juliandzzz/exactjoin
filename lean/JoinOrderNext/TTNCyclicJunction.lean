import JoinOrderNext.TTNCyclicBase

/-!
# The first meeting of the two hubs

At their least common ancestor each child contains only one hub. The last charge of
each nonsingleton child and the junction itself lower-bound every full binary plan,
even when further joins occur above the junction. The budget forces complete coverage
at this meeting and exactly `m` items per child.
-/

namespace JoinOrder.TTN.Cyclic.Instance

open Finset JoinTree

variable {I : Type} [Fintype I] [DecidableEq I] (D : Instance I)

private def last (S : Finset I) : ℕ :=
  if S.Nonempty then D.K * ∏ i ∈ S, D.b i else 0

private theorem last_le {a : Bool} {S : Finset I} {t : JoinTree (Vertex I)}
    (ht : Legal D.net t) (he : t.leafSet = star a S) : D.last S ≤ D.net.work t := by
  unfold last
  split_ifs with hS
  · cases t with
    | leaf v =>
      obtain ⟨i, hi⟩ := hS
      have ha : Sum.inl a ∈ (leaf v).leafSet := by rw [he]; simp
      have hb : Sum.inr i ∈ (leaf v).leafSet := by rw [he]; simpa using hi
      simp at ha hb
      cases ha.trans hb.symm
    | join l r =>
      have hcross := ht.2.2.2
      have hprice : D.d ≤ D.net.price l.leafSet r.leafSet := by
        change D.d ≤ ∏ _e ∈ D.net.cross l.leafSet r.leafSet, D.d
        rw [prod_const]
        simpa using Nat.pow_le_pow_right D.d_pos (show 1 ≤ _ from card_pos.mpr hcross)
      rw [leafSet_join] at he
      rw [Network.work, he, D.size_star]
      apply le_trans _ (Nat.le_add_left _ _)
      calc
        _ = D.d * (D.A * (∏ i ∈ S, D.b i) * D.d ^ (2 * D.m)) := by unfold K; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hprice
  · exact Nat.zero_le _

private def MeetingBelow (W : ℕ) : Prop :=
  ∃ S T : Finset I, Disjoint S T ∧ D.last S + D.last T +
    D.net.price (star false S) (star true T) * D.net.size (star false S ∪ star true T) ≤ W

private theorem MeetingBelow.mono {D : Instance I} {W W' : ℕ}
    (h : D.MeetingBelow W) (hw : W ≤ W') : D.MeetingBelow W' := by
  obtain ⟨S, T, hd, hc⟩ := h
  exact ⟨S, T, hd, hc.trans hw⟩

private theorem star_repr {a : Bool} {V : Finset (Vertex I)}
    (ha : Sum.inl a ∈ V) (hb : Sum.inl (!a) ∉ V) : ∃ S, V = star a S := by
  refine ⟨univ.filter fun i => Sum.inr i ∈ V, ?_⟩
  ext (b | i)
  · cases a <;> cases b <;> simp_all
  · simp

private theorem meeting_join {l r : JoinTree (Vertex I)}
    (hl : Legal D.net l) (hr : Legal D.net r) (hd : Disjoint l.leafSet r.leafSet)
    (hf : Sum.inl false ∈ l.leafSet) (ht : Sum.inl true ∈ r.leafSet) :
    D.MeetingBelow (D.net.work (.join l r)) := by
  obtain ⟨S, hS⟩ := star_repr hf (disjoint_left.mp hd.symm ht)
  obtain ⟨T, hT⟩ := star_repr ht (disjoint_left.mp hd hf)
  rw [hS, hT] at hd
  refine ⟨S, T, star_disjoint.mp hd, ?_⟩
  rw [Network.work, hS, hT]
  exact Nat.add_le_add_right (Nat.add_le_add (D.last_le hl hS) (D.last_le hr hT)) _

private theorem meeting {t : JoinTree (Vertex I)} (h : Legal D.net t)
    (hf : Sum.inl false ∈ t.leafSet) (ht : Sum.inl true ∈ t.leafSet) :
    D.MeetingBelow (D.net.work t) := by
  induction t with
  | leaf v => simp at hf ht; cases hf.trans ht.symm
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, _⟩ := h
    rw [leafSet_join, mem_union] at hf ht
    rcases hf with hf | hf <;> rcases ht with ht | ht
    · exact (ihl hl hf ht).mono (by rw [Network.work]; omega)
    · exact D.meeting_join hl hr hd hf ht
    · have hswap : D.net.work (.join l r) = D.net.work (.join r l) := by
        rw [Network.work, Network.work, Network.price_comm, union_comm, add_comm (D.net.work l)]
      rw [hswap]
      exact D.meeting_join hr hl hd.symm hf ht
    · exact (ihr hr hf ht).mono (by rw [Network.work]; omega)

omit [DecidableEq I] in
private theorem missing_extra {J : Finset I} (h : J.Nonempty) :
    2 * (∏ i ∈ J, D.b i) ≤ ∏ _i ∈ J, D.d := by
  calc
    _ ≤ 2 ^ J.card * ∏ i ∈ J, D.b i := by
      apply Nat.mul_le_mul_right
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ _ from card_pos.mpr h)
    _ = ∏ i ∈ J, 2 * D.b i := by rw [prod_mul_distrib, prod_const]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => D.twice_b_le i

private theorem meeting_full {S T : Finset I} (hd : Disjoint S T)
    (hw : D.net.price (star false S) (star true T) * D.net.size (star false S ∪ star true T)
      < 2 * D.Z) : S ∪ T = univ := by
  by_contra hn
  have hJ : (S ∪ T)ᶜ.Nonempty := nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff _).mp hn)
  rw [D.meeting_charge hd] at hw
  apply hw.not_ge
  calc
    2 * D.Z = D.A ^ 2 * D.d ^ (2 * D.m) * (∏ i ∈ S ∪ T, D.b i) *
        (2 * ∏ i ∈ (S ∪ T)ᶜ, D.b i) := by
      unfold Z
      rw [← prod_mul_prod_compl (S ∪ T) D.b]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (D.missing_extra hJ)

theorem meeting_full_charge {S T : Finset I} (hd : Disjoint S T) (hu : S ∪ T = univ) :
    D.net.price (star false S) (star true T) * D.net.size (star false S ∪ star true T) = D.Z := by
  rw [D.meeting_charge hd, hu]
  simp [Z]

omit [DecidableEq I] in
private theorem short_side {S : Finset I}
    (hw : 2 * D.last S < D.B * (4 * D.s + 1)) : S.card ≤ D.m := by
  by_contra! h
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hprod : 0 < ∏ i ∈ S, D.x i := prod_pos (fun i _ => D.positive i)
  have hlarge : D.B * D.Q ≤ D.last S := by
    rw [last, ite_eq_left hS, D.prod_b, B, mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right D.Q_pos h).trans
      (Nat.le_mul_of_pos_right _ hprod))
  have hsmall := Nat.mul_lt_mul_of_pos_left D.Q_large D.B_pos
  rw [mul_left_comm D.B 2] at hsmall
  omega

omit [DecidableEq I] in
private theorem last_eq {S : Finset I} (h : S.card = D.m) :
    D.last S = D.B * ∏ i ∈ S, D.x i := by
  have hS : S.Nonempty := card_pos.mp (by have := D.hm; omega)
  rw [last, ite_eq_left hS, D.prod_b, h, B, mul_assoc]

/-- The factor sums are integral. The strict half-unit slack cannot hide imbalance. -/
private theorem factors_equal {p q s : ℕ} (hprod : p * q = s ^ 2) (hs : p + q ≤ 2 * s) :
    p = s := by
  have hp : (p : ℤ) * q = (s : ℤ) ^ 2 := by exact_mod_cast hprod
  have hsq : ((p : ℤ) + q) ^ 2 ≤ (2 * (s : ℤ)) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hs 2
  have he : (p : ℤ) = q := by
    by_contra hn
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith
  have he' : p = q := by exact_mod_cast he
  rw [← he', ← sq] at hprod
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hprod

/-- Soundness quantifies over unrestricted full binary plans, not only two-star plans. -/
theorem soundness (h : Passes D.net D.U) : D.Partition := by
  obtain ⟨t, ht, ht', hw⟩ := h
  obtain ⟨S, T, hd, hc⟩ := D.meeting ht (by rw [ht']; simp) (by rw [ht']; simp)
  rw [D.passes_iff] at hw
  have hu := D.meeting_full hd (by have := D.Z_large; omega)
  rw [D.meeting_full_charge hd hu] at hc
  have hc' : S.card + T.card = 2 * D.m := by
    rw [← card_union_of_disjoint hd, hu, card_univ, D.count]
  have hS : S.card ≤ D.m := D.short_side (by omega)
  have hT : T.card ≤ D.m := D.short_side (by omega)
  have hs : S.card = D.m := by omega
  have ht : T.card = D.m := by omega
  rw [D.last_eq hs, D.last_eq ht, ← mul_add] at hc
  refine ⟨S, hs, factors_equal (q := ∏ i ∈ T, D.x i) ?_ ?_⟩
  · rw [← prod_union hd, hu, D.square]
  · have hlt : D.B * (2 * ((∏ i ∈ S, D.x i) + ∏ i ∈ T, D.x i)) < D.B * (4 * D.s + 1) := by
      rw [mul_left_comm D.B 2]
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega

end JoinOrder.TTN.Cyclic.Instance

import JoinOrderNext.TTNSpiderPlan
import JoinOrderNext.TTNSpiderBits

/-!
# Pure spider reduction with an integer threshold

The diameter is measured in edges of the constructed network, ignoring storage orientation.
A distance label from a chosen tip certifies the lower bound against *all* walks. The
threshold is integral, and the strict gap rules out a tie at the minimum work.
-/

namespace JoinOrder.TTN.Spider

open Finset Vertex

/-- An undirected walk of exactly the indicated length, with repetitions allowed. -/
inductive EdgeWalk {V : Type} [DecidableEq V] (G : Network V) : V → V → ℕ → Prop
  | nil (x : V) : EdgeWalk G x x 0
  | cons {x y z : V} {n : ℕ} : ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges) →
      EdgeWalk G y z n → EdgeWalk G x z (n + 1)

/-- All pairs are within `k` edges, and some pair is exactly `k` edges apart. -/
def HasDiameter {V : Type} [DecidableEq V] (G : Network V) (k : ℕ) : Prop :=
  (∀ x y, ∃ n ≤ k, EdgeWalk G x y n) ∧
  ∃ x y, EdgeWalk G x y k ∧ ∀ n, EdgeWalk G x y n → k ≤ n

namespace Instance

variable {I : Type} [DecidableEq I] [Fintype I] (J : Instance I)

private theorem from_hub (y : Vertex I) : ∃ n ≤ 2, EdgeWalk J.network hub y n := by
  cases y with
  | hub => exact ⟨0, by decide, .nil _⟩
  | mid i => exact ⟨1, by decide, .cons (.inl (J.edges_iff.mpr (.inl ⟨i, rfl⟩))) (.nil _)⟩
  | tip i =>
    refine ⟨2, le_rfl, .cons (y := mid i) (.inl (J.edges_iff.mpr (.inl ⟨i, rfl⟩))) ?_⟩
    exact .cons (.inl (J.edges_iff.mpr (.inr ⟨i, rfl⟩))) (.nil _)

theorem diameter_upper (x y : Vertex I) : ∃ n ≤ 4, EdgeWalk J.network x y n := by
  obtain ⟨n, hn, h⟩ := J.from_hub y
  cases x with
  | hub => exact ⟨n, by omega, h⟩
  | mid i => exact ⟨n + 1, by omega, .cons (.inr (J.edges_iff.mpr (.inl ⟨i, rfl⟩))) h⟩
  | tip i =>
    refine ⟨n + 2, by omega, .cons (y := mid i) (.inr (J.edges_iff.mpr (.inr ⟨i, rfl⟩))) ?_⟩
    exact .cons (.inr (J.edges_iff.mpr (.inl ⟨i, rfl⟩))) h

private def level (i : I) : Vertex I → ℕ
  | .hub => 2
  | .mid j => if i = j then 1 else 3
  | .tip j => if i = j then 0 else 4

private theorem level_bound (i : I) {x y : Vertex I} {n : ℕ} (h : EdgeWalk J.network x y n) :
    level i y ≤ level i x + n := by
  induction h with
  | nil => exact le_rfl
  | @cons x y z n he _ ih =>
    have hxy : level i y ≤ level i x + 1 := by
      simp only [J.edges_iff, stem, twig, Prod.mk.injEq] at he
      rcases he with ((⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) | (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)) <;>
        simp only [level] <;> split <;> decide
    omega

theorem diameter_lower {i j : I} (hne : i ≠ j) {n : ℕ}
    (h : EdgeWalk J.network (tip i) (tip j) n) : 4 ≤ n := by
  simpa [level, hne] using J.level_bound i h

theorem diameter_four (h : 2 ≤ Fintype.card I) : HasDiameter J.network 4 := by
  obtain ⟨i, _, j, _, hne⟩ := one_lt_card.mp (show 1 < #(univ : Finset I) from h)
  obtain ⟨n, hn, hw⟩ := J.diameter_upper (tip i) (tip j)
  obtain rfl := le_antisymm hn (J.diameter_lower hne hw)
  exact ⟨J.diameter_upper, tip i, tip j, hw, fun _ => J.diameter_lower hne⟩

theorem nonunit : ∀ e ∈ J.network.edges, 2 ≤ J.network.dim e := by
  intro e he
  rcases J.edges_iff.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ((J.d_gt_two i).trans (J.d_lt_D i)).le
  · exact (J.d_gt_two i).le

theorem integer_lt_iff :
    (∃ t, J.network.On t univ ∧ J.network.work t < J.integerThreshold) ↔
    ∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T := by
  rw [← J.exists_plan_lt_iff, ← J.integerThreshold_eq]
  simp only [Nat.cast_lt]

/-- A non-strict comparison still rejects every NO instance. This uses the strict
lower separation, not the mere integrality of the bills or threshold. -/
theorem integer_le_iff :
    (∃ t, J.network.On t univ ∧ J.network.work t ≤ J.integerThreshold) ↔
    ∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T := by
  constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨A, ha⟩ := J.split_exists ht
    have hu : (J.network.work t : ℚ) ≤ J.U := by
      rw [← J.integerThreshold_eq]
      exact_mod_cast hw
    have hz : 0 < (J.Z : ℚ) := by exact_mod_cast J.Z_pos
    have hF : J.F A ≤ normalizedThreshold J.u J.ε J.T :=
      (mul_le_mul_iff_right₀ hz).mp ((J.lower ha).trans hu)
    have hmass : (∑ i, J.u i) ≤ 1 / 1000 := J.sum_u ▸ J.t_le
    refine ⟨A, (normalizedCost_le_iff (u := J.u) J.ε_pos J.T_le (fun _ => rfl) hmass ?_ J.inv_c_eq
      ?_ ?_).mp hF⟩
    · rw [J.sum_u]; exact J.gap_lt
    · intro i _
      exact suffix_bounds (fun j => (J.u_pos j).le) hmass _
    · rw [J.sum_u]
      exact ⟨by positivity, J.bill_le Aᶜ⟩
  · intro h
    obtain ⟨t, ht, hw⟩ := J.integer_lt_iff.mpr h
    exact ⟨t, ht, hw.le⟩

/-- The pure length-two spider construction: a diameter-four tree, nonunit bonds,
a positive integer threshold, polynomial binary size, and both exact decision tests
over all feasible binary contraction plans, including the final merge. -/
theorem pure_reduction (h : 2 ≤ Fintype.card I) :
    J.network.Tree univ ∧ HasDiameter J.network 4 ∧
    (∀ e ∈ J.network.edges, 2 ≤ J.network.dim e) ∧
    0 < J.integerThreshold ∧ (J.integerThreshold : ℚ) = J.U ∧
    J.dimensionBits + J.integerThreshold.size ≤ bitBudget J.inputBits ∧
    J.intermediateBits ≤ intermediateBudget J.inputBits ∧
    ((∃ t, J.network.On t univ ∧ J.network.work t < J.integerThreshold) ↔
      ∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T) ∧
    ((∃ t, J.network.On t univ ∧ J.network.work t ≤ J.integerThreshold) ↔
      ∃ A : Finset I, (∑ i ∈ A, J.w i) = J.T) :=
  ⟨J.network_tree, J.diameter_four h, J.nonunit, J.integerThreshold_pos, J.integerThreshold_eq,
    J.integerOutputBits_le, J.bit_bounds.2, J.integer_lt_iff, J.integer_le_iff⟩

end Instance

end JoinOrder.TTN.Spider

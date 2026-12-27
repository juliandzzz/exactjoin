module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# State and transition counts for a symmetric spider

A center state records the number of legs at each prefix length, including zero.
All legs share one table of nonempty intervals.
-/

namespace JoinOrder.SymmetricSpider

abbrev Hist (ℓ : ℕ) := Fin (ℓ + 1) → ℕ

abbrev CenterHist (k ℓ : ℕ) := {h : Hist ℓ // ∑ t, h t = k}

abbrev Interval (ℓ : ℕ) := {ab : Fin ℓ × Fin ℓ // ab.1 ≤ ab.2}

noncomputable instance (k ℓ : ℕ) : Fintype (CenterHist k ℓ) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (ℓ + 1)) k)

theorem card_center_histograms (k ℓ : ℕ) :
    Fintype.card (CenterHist k ℓ) = (k + ℓ).choose ℓ := by
  rw [Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (ℓ + 1)) k).symm,
    Sym.card_sym_eq_choose, Fintype.card_fin, show ℓ + 1 + k - 1 = k + ℓ by omega]
  exact Nat.choose_symm_of_eq_add rfl

private theorem sum_choose_fin (n r : ℕ) :
    (∑ i : Fin n, i.val.choose r) = n.choose (r + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose r)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- A nonempty half-open interval with endpoints among `n` boundaries. -/
abbrev BoundaryPair (n : ℕ) := {jt : Fin n × Fin n // jt.1 < jt.2}

theorem card_boundary_pairs (n : ℕ) :
    Fintype.card (BoundaryPair n) = n.choose 2 := by
  let e : BoundaryPair n ≃ Σ t : Fin n, Fin t.val :=
    { toFun := fun ⟨(j, t), h⟩ => ⟨t, ⟨j, h⟩⟩
      invFun := fun ⟨t, j⟩ => ⟨(⟨j, j.isLt.trans t.isLt⟩, t), j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simpa only [Fintype.card_fin, Nat.choose_one_right] using sum_choose_fin n 1

/-- Inclusive leg indices `[a, b]` correspond to prefix boundaries `[a, b + 1)`. -/
def intervalEquivBoundaries (ℓ : ℕ) : Interval ℓ ≃ BoundaryPair (ℓ + 1) where
  toFun := fun ⟨(a, b), h⟩ => ⟨(a.castSucc, b.succ), Fin.castSucc_lt_succ_iff.mpr h⟩
  invFun := fun ⟨(a, b), h⟩ =>
    have hab : a.val < b.val := h
    ⟨(⟨a, by omega⟩, ⟨b.val - 1, by omega⟩), Nat.le_sub_one_of_lt hab⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    have hab : a.val < b.val := h
    apply Subtype.ext
    exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel (by omega)))

theorem card_leg_intervals (ℓ : ℕ) :
    Fintype.card (Interval ℓ) = (ℓ + 1).choose 2 := by
  rw [Fintype.card_congr (intervalEquivBoundaries ℓ), card_boundary_pairs]

theorem card_total_states (k ℓ : ℕ) :
    Fintype.card (CenterHist k ℓ ⊕ Interval ℓ) = (k + ℓ).choose ℓ + (ℓ + 1).choose 2 := by
  rw [Fintype.card_sum, card_center_histograms, card_leg_intervals]

theorem card_total_states_10_3 : Fintype.card (CenterHist 10 3 ⊕ Interval 3) = 292 := by
  rw [card_total_states]
  decide

/-- A cut shortens a nonempty prefix of length `t` to `j < t`. -/
abbrev CenterCutTransition (k ℓ : ℕ) :=
  Σ jt : BoundaryPair (ℓ + 1), {h : CenterHist k ℓ // 0 < h.val jt.val.2}

/-- Removing one leg with prefix length `t` leaves an unrestricted histogram on `k - 1` legs. -/
private theorem card_histograms_pos (k ℓ : ℕ) (hk : 1 ≤ k) (t : Fin (ℓ + 1)) :
    Fintype.card {h : CenterHist k ℓ // 0 < h.val t} = (k + ℓ - 1).choose ℓ := by
  let δ : Hist ℓ := fun i => if i = t then 1 else 0
  have sum_δ : ∑ i, δ i = 1 := by simp [δ]
  let addLeg : CenterHist (k - 1) ℓ → {h : CenterHist k ℓ // 0 < h.val t} :=
    fun h => ⟨⟨h.val + δ, by
      simp [Finset.sum_add_distrib, h.property, sum_δ, Nat.sub_add_cancel hk]⟩, by simp [δ]⟩
  have bij : Function.Bijective addLeg := by
    constructor
    · intro h g he
      exact Subtype.ext (add_right_cancel (congrArg (fun x => x.val.val) he))
    · rintro ⟨h, ht⟩
      have hδ (i) : δ i ≤ h.val i := by
        by_cases hit : i = t <;> simp [δ, hit, show 1 ≤ h.val t from ht]
      have total : ∑ i, (h.val i - δ i) = k - 1 := by
        rw [Finset.sum_tsub_distrib _ (fun i _ => hδ i), sum_δ, h.property]
      refine ⟨⟨h.val - δ, total⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact funext fun i => Nat.sub_add_cancel (hδ i)
  rw [← Fintype.card_of_bijective bij, card_center_histograms, show k - 1 + ℓ = k + ℓ - 1 by omega]

theorem card_center_cuts (k ℓ : ℕ) (hk : 1 ≤ k) :
    Fintype.card (CenterCutTransition k ℓ) = (ℓ + 1).choose 2 * (k + ℓ - 1).choose ℓ := by
  unfold CenterCutTransition
  rw [Fintype.card_sigma]
  simp [card_histograms_pos k ℓ hk, card_boundary_pairs]

/-- Splitting a leg interval `[a, b)` at a strictly internal boundary `j`. -/
abbrev IntervalSplitTransition (ℓ : ℕ) :=
  {p : Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

theorem card_interval_splits (ℓ : ℕ) :
    Fintype.card (IntervalSplitTransition ℓ) = (ℓ + 1).choose 3 := by
  let e : IntervalSplitTransition ℓ ≃ Σ b : Fin (ℓ + 1), BoundaryPair b.val :=
    { toFun := fun ⟨(a, j, b), haj, hjb⟩ =>
        ⟨b, ⟨(⟨a, haj.trans hjb⟩, ⟨j, hjb⟩), haj⟩⟩
      invFun := fun ⟨b, (a, j), haj⟩ =>
        ⟨(⟨a, a.isLt.trans b.isLt⟩, ⟨j, j.isLt.trans b.isLt⟩, b), haj, j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_boundary_pairs]
  exact sum_choose_fin (ℓ + 1) 2

end JoinOrder.SymmetricSpider

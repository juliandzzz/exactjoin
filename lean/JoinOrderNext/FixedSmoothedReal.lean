import JoinOrderNext.FixedSmoothed
import JoinOrderNext.FixedSmoothedRange

/-! Continuous log noise on arbitrary query graphs. This does not coerce real
draws to rationals. For rational realizations `FixedSmoothed.optimum` works
directly with the model’s exact `COut`. -/

namespace JoinOrder.FixedSmoothed

open Bottleneck FixedSmoothedRange QueryGraph Finset ExcessPrefix

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {t : JoinTree V}

/-- Perturbed prices on base and edge centers `2^(L*x)`. -/
theorem price_as_product (p : Problem V) (w : Coeff V ℤ) (z : Coeff V ℝ)
    (L : ℕ) (S : Finset V) :
    price p w z L S =
      (∏ v ∈ S, (center L (w.vertex v) : ℝ) * (2:ℝ) ^ z.vertex v) *
      ∏ e ∈ edgesIn (queryEdges p) S, (center L (w.edge e) : ℝ) * (2:ℝ) ^ z.edge e := by
  have h2 : (0:ℝ) < 2 := by norm_num
  unfold price total
  push_cast
  simp only [mul_add,mul_sum,Real.rpow_add h2,Real.rpow_sum_of_pos h2,center_cast,prod_mul_distrib]
  ring

def driftBound (n : ℕ) (B : ℝ) : ℝ := ((n:ℝ) + n*n)*B

/-- Simultaneous binary-log envelope, without any independence assumptions. -/
theorem error_bound (z : Coeff V ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ v, |z.vertex v| ≤ B) (he : ∀ e ∈ queryEdges p, |z.edge e| ≤ B)
    (S : Finset V) : |total p z S| ≤ driftBound (Fintype.card V) B := by
  let E := edgesIn (queryEdges p) S
  calc
    |total p z S| ≤ |∑ v ∈ S, z.vertex v| + |∑ e ∈ E, z.edge e| := abs_add_le _ _
    _ ≤ (∑ _ ∈ S, B) + ∑ _ ∈ E, B := add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => hv v))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e h => he e (mem_filter.mp h).1))
    _ = ((S.card:ℝ) + E.card)*B := by simp [add_mul]
    _ ≤ driftBound (Fintype.card V) B := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact_mod_cast Nat.add_le_add (card_le_univ S) (edgeCount p S)

/-- With `n + 2(n+n²)B < L`, *every* original YES certificate is strictly
cheaper than the threshold and *every* violator is strictly more expensive. -/
theorem real_margin (w : Coeff V ℤ) (z : Coeff V ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ v, |z.vertex v| ≤ B) (he : ∀ e ∈ queryEdges p, |z.edge e| ≤ B)
    {L : ℕ} (scale : 2 * driftBound (Fintype.card V) B + Fintype.card V < L)
    (ht : IsValidPlan p t) (T : ℤ) :
    let D := driftBound (Fintype.card V) B
    let cap := (2:ℝ) ^ ((L:ℝ)*T + D + Fintype.card V)
    let ok := Within (total p w) T t
    let value := cost (price p w z L) t
    (ok → value < cap) ∧ (¬ok → cap < value) := by
  intro D cap ok value
  let n := Fintype.card V
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hn := index_count ht
  have err (S) : |total p z S| ≤ D := error_bound z hb hv he S
  constructor
  · intro yes
    let U := (2:ℝ) ^ ((L:ℝ)*T + D)
    have hu : 0 < U := by unfold U; positivity
    have hlt : (n:ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    calc
      value ≤ ∑ _ : Index t, U := by
        apply sum_le_sum
        intro i _
        have hle := (within_iff_supports _ _ _).mp yes _ (List.get_mem _ i)
        apply Real.rpow_le_rpow_of_exponent_le h₂.le
        exact add_le_add (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hle) (Nat.cast_nonneg _))
          (abs_le.mp (err _)).2
      _ ≤ n * U := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt (show Fintype.card (Index t) < n by omega)) hu.le
      _ < 2 ^ n * U := mul_lt_mul_of_pos_right hlt hu
      _ = cap := by
        unfold cap
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, mul_comm]
  · intro no
    change ¬ Within (total p w) T t at no
    rw [within_iff_supports] at no
    push Not at no
    obtain ⟨S,hs,hb⟩ := no
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i : Index t => price p w z L (support t i))
      (fun _ _ => by unfold price; positivity) (mem_univ i))
    apply Real.rpow_lt_rpow_of_exponent_lt h₂
    have gap : (T:ℝ) + 1 ≤ total p w (support t i) := by
      exact_mod_cast (show T + 1 ≤ total p w (support t i) by exact hb)
    have hx := (abs_le.mp (err (support t i))).1
    change 2*D + Fintype.card V < (L:ℝ) at scale
    linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

end JoinOrder.FixedSmoothed

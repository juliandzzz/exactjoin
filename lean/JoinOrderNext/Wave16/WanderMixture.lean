module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balance weights for finite join walks

A proposal gives *per attempt* probabilities on the answers, not probabilities
conditional on success. Missing mass goes to a single failure outcome. The
comparison bounds apply to any finite family of such proposals, with signed
payloads. The three-path examples use degree blocks to group equiprobable answers.
-/

namespace JoinOrder.Wave16.WanderMixture

open Finset

section Balance

variable {R W K : Type*} [Field K] [LinearOrder K]

/-- Every answer is reachable, but a walk may die before producing one. -/
structure Proposal (A : Finset W) (p : W → K) : Prop where
  full : ∀ w ∈ A, 0 < p w
  mass : ∑ w ∈ A, p w ≤ 1

/-- Root-selection probabilities may vanish for the component and convexity bounds. -/
structure Weights (S : Finset R) (α : R → K) : Prop where
  nonneg : ∀ r ∈ S, 0 ≤ α r
  total : ∑ r ∈ S, α r = 1

def mix (S : Finset R) (α : R → K) (p : R → W → K) (w : W) : K :=
  ∑ r ∈ S, α r * p r w

/-- Expectation over one attempt, with `none` denoting failure. -/
def expect (A : Finset W) (p : W → K) (g : Option W → K) : K :=
  (1 - ∑ w ∈ A, p w) * g none + ∑ w ∈ A, p w * g (some w)

def estimate (f p : W → K) : Option W → K
  | none => 0
  | some w => f w / p w

def secondMoment (A : Finset W) (f p : W → K) : K :=
  expect A p fun x => estimate f p x ^ 2

variable {S : Finset R} {A : Finset W} {α : R → K} {p : R → W → K}

theorem mix_proposal [IsStrictOrderedRing K] (hα : Weights S α) (hp : ∀ r ∈ S, Proposal A (p r)) :
    Proposal A (mix S α p) where
  full w hw := by
    obtain ⟨r, hr, h⟩ := (sum_pos_iff_of_nonneg hα.nonneg).mp (by rw [hα.total]; exact zero_lt_one)
    exact sum_pos' (fun i hi => mul_nonneg (hα.nonneg i hi) ((hp i hi).full w hw).le)
      ⟨r, hr, mul_pos h ((hp r hr).full w hw)⟩
  mass := by
    unfold mix
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) hα.total.le
    intro r hr
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hα.nonneg r hr) (hp r hr).mass

variable (f : W → K)

/-- Selecting a root and then attempting one walk gives exactly the mixture
law, including its failure atom. No success-rate normalization is involved. -/
theorem expect_mix (hα : Weights S α) (p : R → W → K) (A : Finset W) (g : Option W → K) :
    expect A (mix S α p) g = ∑ r ∈ S, α r * expect A (p r) g := by
  have fail : 1 - ∑ w ∈ A, mix S α p w = ∑ r ∈ S, α r * (1 - ∑ w ∈ A, p r w) := by
    simp only [mix, mul_sub, mul_one, mul_sum, sum_sub_distrib, hα.total]
    rw [sum_comm]
  rw [expect, fail]
  simp only [expect, mul_add, mul_sum, sum_add_distrib, mix, sum_mul, mul_assoc]
  rw [sum_comm (s := A)]

omit [LinearOrder K] in
/-- On success, the uniform-root weight is `n f` divided by the sum of
the per-attempt probabilities, not by the probability under the drawn root. -/
theorem uniform_estimate (S : Finset R) (p : R → W → K) (w : W) :
    estimate f (mix S (fun _ => 1 / (S.card : K)) p) (some w) =
      S.card * f w / ∑ r ∈ S, p r w := by
  rw [estimate, mix, ← mul_sum, one_div, inv_mul_eq_div, div_div_eq_mul_div, mul_comm]

theorem unbiased {q : W → K} (hq : Proposal A q) :
    expect A q (estimate f q) = ∑ w ∈ A, f w := by
  simp only [expect, estimate, mul_zero, zero_add]
  exact sum_congr rfl fun w hw => mul_div_cancel₀ _ (hq.full w hw).ne'

theorem secondMoment_eq {q : W → K} (hq : Proposal A q) :
    secondMoment A f q = ∑ w ∈ A, f w ^ 2 / q w := by
  simp only [secondMoment, expect, estimate, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  refine sum_congr rfl fun w hw => ?_
  rw [sq, ← mul_assoc, mul_div_cancel₀ _ (hq.full w hw).ne', ← mul_div_assoc, sq]

variable [IsStrictOrderedRing K]

/-- Cauchy–Schwarz on the roots for each answer. This compares to the same
random choice of root using its own conditional weight, even for unequal failure rates. -/
theorem balance_le_average (hα : Weights S α) (hp : ∀ r ∈ S, Proposal A (p r)) :
    secondMoment A f (mix S α p) ≤ ∑ r ∈ S, α r * secondMoment A f (p r) := by
  have hq := mix_proposal hα hp
  rw [secondMoment_eq f hq]
  calc
    _ ≤ ∑ w ∈ A, ∑ r ∈ S, α r * (f w ^ 2 / p r w) := by
      refine sum_le_sum fun w hw => (div_le_iff₀ (hq.full w hw)).2 ?_
      have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (r := fun r => α r * f w) (f := fun r => α r * (f w ^ 2 / p r w))
        (g := fun r => α r * p r w)
        (fun r hr => mul_nonneg (hα.nonneg r hr)
          (div_nonneg (sq_nonneg _) ((hp r hr).full w hw).le))
        (fun r hr => mul_nonneg (hα.nonneg r hr) ((hp r hr).full w hw).le)
        (fun r hr => by
          rw [mul_pow, mul_mul_mul_comm (α r) (_ / _),
            div_mul_cancel₀ _ ((hp r hr).full w hw).ne', sq (α r)])
      rwa [← sum_mul, hα.total, one_mul] at cs
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_sum, secondMoment_eq f (hp r hr)]

/-- An included component retains at least its selection probability times
its answer probability, regardless of the other components. -/
theorem balance_le_component (hα : Weights S α) (hp : ∀ r ∈ S, Proposal A (p r))
    {r : R} (hr : r ∈ S) (ha : 0 < α r) :
    secondMoment A f (mix S α p) ≤ secondMoment A f (p r) / α r := by
  rw [secondMoment_eq f (mix_proposal hα hp), secondMoment_eq f (hp r hr),
    div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun w hw => ?_
  have lower : α r * p r w ≤ mix S α p w :=
    single_le_sum (f := fun i => α i * p i w)
      (fun i hi => mul_nonneg (hα.nonneg i hi) ((hp i hi).full w hw).le) hr
  rw [← div_eq_mul_inv, div_div, mul_comm (p r w)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ha ((hp r hr).full w hw)) lower

/-- The factor `1 / min α` holds against the best single root. -/
theorem balance_le_best (hS : S.Nonempty) (hα : Weights S α) (ha : ∀ r ∈ S, 0 < α r)
    (hp : ∀ r ∈ S, Proposal A (p r)) :
    secondMoment A f (mix S α p) ≤
      (1 / S.inf' hS α) * S.inf' hS (fun r => secondMoment A f (p r)) := by
  obtain ⟨r, hr, hbest⟩ := S.exists_mem_eq_inf' hS (fun r => secondMoment A f (p r))
  obtain ⟨i, hi, hmin⟩ := S.exists_mem_eq_inf' hS α
  have pos : 0 < S.inf' hS α := hmin.symm ▸ ha i hi
  have nn : 0 ≤ secondMoment A f (p r) := by
    rw [secondMoment_eq f (hp r hr)]
    exact sum_nonneg fun w hw => div_nonneg (sq_nonneg _) ((hp r hr).full w hw).le
  rw [hbest, one_div, mul_comm, ← div_eq_mul_inv]
  exact (balance_le_component f hα hp hr (ha r hr)).trans
    (div_le_div_of_nonneg_left nn pos (inf'_le α hr))

/-- Uniform selection over all included roots gives factor `S.card`. -/
theorem uniform_le_best (hS : S.Nonempty) (hp : ∀ r ∈ S, Proposal A (p r)) :
    secondMoment A f (mix S (fun _ => 1 / (S.card : K)) p) ≤
      S.card * S.inf' hS (fun r => secondMoment A f (p r)) := by
  have hc : 0 < (S.card : K) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have pos : 0 < 1 / (S.card : K) := one_div_pos.mpr hc
  have hα : Weights S (fun _ => 1 / (S.card : K)) :=
    ⟨fun _ _ => pos.le, by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']⟩
  simpa only [inf'_const, one_div, inv_inv] using
    balance_le_best f hS hα (fun _ _ => pos) hp

end Balance

/-! ## Three-path walk laws

In both examples the endpoint tables have the same key multiplicities. A key
class consists of `keys` labels with identical endpoint multiplicity `payload`
and identical B row and column degree `degree`. A block comprises `copies` B
edges with the given source and target classes; every edge gives `p * q` answers.
-/

structure Path (I E : Type*) where
  keys : I → ℕ
  payload : I → ℕ
  degree : I → ℕ
  src : E → I
  dst : E → I
  copies : E → ℕ

noncomputable section

namespace Path

variable {I E : Type*} (d : Path I E)

def reverse : Path I E := { d with src := d.dst, dst := d.src }

def answers (e : E) : ℕ := d.copies e * d.payload (d.src e) * d.payload (d.dst e)

/-- Distinguish all full row combinations, including those in the same block. -/
abbrev Answer := Σ e, Fin (d.answers e)

variable [Fintype I] [Fintype E]

/-- Positive classes with the stated B marginals on both sides. -/
def Reduced [DecidableEq I] : Prop :=
  (∀ e, 0 < d.copies e) ∧ ∀ i, 0 < d.keys i ∧ 0 < d.payload i ∧ 0 < d.degree i ∧
    (∑ e, if d.src e = i then d.copies e else 0) = d.keys i * d.degree i ∧
    (∑ e, if d.dst e = i then d.copies e else 0) = d.keys i * d.degree i

def endpointSize : ℕ := ∑ i, d.keys i * d.payload i

def middleSize : ℕ := ∑ e, d.copies e

def counts : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d.endpointSize, d.middleSize, d.endpointSize,
    ∑ e, d.copies e * d.payload (d.src e), ∑ e, d.copies e * d.payload (d.dst e),
    ∑ e, d.answers e)

/-- Per-answer probabilities: start uniformly, then make two uniform lookups. -/
def left (e : E) : ℝ :=
  1 / (d.endpointSize * (d.degree (d.src e) : ℝ) * d.payload (d.dst e))

def middle (e : E) : ℝ :=
  1 / (d.middleSize * (d.payload (d.src e) : ℝ) * d.payload (d.dst e))

def right (e : E) : ℝ :=
  1 / (d.endpointSize * (d.payload (d.src e) : ℝ) * d.degree (d.dst e))

def endpoints (x : ℝ) (e : E) : ℝ := x * d.left e + (1 - x) * d.right e

/-- Each answer has positive mass and the successful walks exhaust all mass. -/
def Normalized (p : E → ℝ) : Prop :=
  (∀ e, 0 < p e) ∧ (∑ w : d.Answer, p w.1) = 1

omit [Fintype I] in
theorem Normalized.proposal {p : E → ℝ} (h : d.Normalized p) :
    Proposal univ (fun w : d.Answer => p w.1) :=
  ⟨fun w _ => h.1 w.1, h.2.le⟩

def RootLaws : Prop := d.Normalized d.left ∧ d.Normalized d.middle ∧ d.Normalized d.right

/-- Use the same one-attempt COUNT moment as in the universal bound. -/
def moment (p : E → ℝ) : ℝ :=
  secondMoment univ (fun _ => 1) (fun w : d.Answer => p w.1)

omit [Fintype I] in
theorem moment_eq (p : E → ℝ) : d.moment p = ∑ e, (d.answers e : ℝ) / p e := by
  simp only [moment, secondMoment, expect, estimate, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_add, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p e = 0
  · simp [h]
  · field_simp

def oracle : ℝ := min (d.moment d.left) (min (d.moment d.middle) (d.moment d.right))

/-- Randomly select a root and divide by *that root's* probability. -/
def conditional (x y z : ℝ) : ℝ :=
  x * d.moment d.left + y * d.moment d.middle + z * d.moment d.right

end Path

/-! ## Hidden middle: a complete `t² × t²` block and a matching of size `t³`. -/

def hidden (t : ℕ) : Path Bool Bool where
  keys hot := if hot then t ^ 2 else t ^ 3
  payload _ := 1
  degree hot := if hot then t ^ 2 else 1
  src := id
  dst := id
  copies hot := if hot then t ^ 4 else t ^ 3

theorem hidden_reduced {t : ℕ} (ht : 0 < t) : (hidden t).Reduced := by
  unfold Path.Reduced
  constructor
  · intro e; cases e <;> simp [hidden] <;> positivity
  · intro i; cases i <;> simp [hidden, ht]
    ring

private theorem hidden_endpoints (t : ℕ) (x : ℝ) :
    (hidden t).endpoints x = (hidden t).left ∧ (hidden t).right = (hidden t).left := by
  have h : (hidden t).right = (hidden t).left := by
    funext e
    simp [Path.left, Path.right, hidden]
  refine ⟨?_, h⟩
  funext e
  rw [Path.endpoints, h]
  ring

theorem hidden_normalized {t : ℕ} (ht : 0 < t) : (hidden t).RootLaws := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Path.RootLaws, (hidden_endpoints t 0).2]
  simp only [Path.Normalized, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp [Path.answers, Path.left, Path.middle, Path.endpointSize, Path.middleSize, hidden, ht']
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩ <;> field_simp

private theorem hidden_moments (t : ℕ) :
    (hidden t).moment (hidden t).left =
      ((t : ℝ) ^ 4 * t ^ 2 + t ^ 3) * (t ^ 2 + t ^ 3) ∧
    (hidden t).moment (hidden t).middle = ((t : ℝ) ^ 4 + t ^ 3) ^ 2 := by
  simp [Path.moment_eq, Path.answers, Path.left, Path.middle, Path.endpointSize,
    Path.middleSize, hidden]
  constructor <;> ring

/-- The uniform B start attains the three-root oracle, including the tie at `t = 1`. -/
theorem hidden_oracle (t : ℕ) :
    (hidden t).oracle = (hidden t).moment (hidden t).middle ∧
    (hidden t).moment (hidden t).middle = ((t : ℝ) ^ 4 + t ^ 3) ^ 2 := by
  obtain ⟨hl, hm⟩ := hidden_moments t
  have h : (hidden t).moment (hidden t).middle ≤ (hidden t).moment (hidden t).left := by
    rw [hl, hm, ← sub_nonneg]
    convert mul_nonneg (sq_nonneg ((t : ℝ) - 1))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 5) (sq_nonneg ((t : ℝ) + 1)))
      using 1
    ring
  refine ⟨?_, hm⟩
  rw [Path.oracle, (hidden_endpoints t 0).2, min_eq_left h, min_eq_right h]

/-- Z82: the two endpoint laws coincide, so even adapting their relative
weights cannot improve the ratio. The identity holds for every affine weight. -/
theorem hidden_ratio {t : ℕ} (ht : 0 < t) (x : ℝ) :
    (hidden t).moment ((hidden t).endpoints x) / (hidden t).oracle =
      (t : ℝ) - 1 + 1 / t := by
  rw [(hidden_endpoints t x).1, (hidden_moments t).1, (hidden_oracle t).1, (hidden_oracle t).2]
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  field_simp
  ring

theorem hidden_unbounded (C : ℝ) :
    ∃ t : ℕ, 0 < t ∧ (hidden t).Reduced ∧ (hidden t).RootLaws ∧ ∀ x : ℝ,
      C < (hidden t).moment ((hidden t).endpoints x) / (hidden t).oracle := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n + 1, Nat.succ_pos _, hidden_reduced (Nat.succ_pos _),
    hidden_normalized (Nat.succ_pos _), fun x => ?_⟩
  rw [hidden_ratio (Nat.succ_pos _), Nat.cast_succ, add_sub_cancel_right]
  exact hn.trans (lt_add_of_pos_right _ (by positivity))

/-! ## Transposed twins: cycle, seven bidirectional spokes, 64 singleton loops. -/

/-- Key classes: labels 0, 1, 2, the spoke leaves, and the isolated labels.
Blocks: three cycle edges, outgoing and incoming spokes, and loops. -/
def twin : Path (Fin 5) (Fin 6) where
  keys := ![1, 1, 1, 7, 64]
  payload := ![1, 8, 64, 1, 1]
  degree := ![1, 8, 1, 1, 1]
  src := ![0, 1, 2, 1, 3, 4]
  dst := ![1, 2, 0, 3, 1, 4]
  copies := ![1, 1, 1, 7, 7, 64]

/-- Z80: the stated degree classes are realized on both sides, with the
same connected counts in order `A, B, C, AB, BC, ABC`. -/
theorem twin_counts :
    twin.Reduced ∧ twin.reverse.Reduced ∧
    twin.counts = (144, 81, 144, 200, 200, 760) ∧ twin.reverse.counts = twin.counts := by
  unfold Path.Reduced
  decide

theorem twin_normalized : twin.RootLaws ∧ twin.reverse.RootLaws := by
  norm_num [Path.RootLaws, Path.Normalized, Fintype.sum_sigma, Path.answers,
    Path.left, Path.middle, Path.right, Path.endpointSize, Path.middleSize,
    Path.reverse, twin, Fin.sum_univ_succ, Fin.forall_fin_succ]

theorem twin_moments :
    (twin.moment twin.left, twin.moment twin.middle, twin.moment twin.right) =
      (37905408, 21648384, 1327104) ∧
    (twin.reverse.moment twin.reverse.left, twin.reverse.moment twin.reverse.middle,
      twin.reverse.moment twin.reverse.right) = (1327104, 21648384, 37905408) := by
  norm_num [Path.moment_eq, Path.answers, Path.left, Path.middle, Path.right,
    Path.endpointSize, Path.middleSize, Path.reverse, twin, Fin.sum_univ_succ]

theorem twin_balance :
    twin.moment (twin.endpoints (1 / 2)) = 1327104 ∧
    twin.reverse.moment (twin.reverse.endpoints (1 / 2)) = 1327104 := by
  norm_num [Path.moment_eq, Path.answers, Path.endpoints, Path.left, Path.right,
    Path.endpointSize, Path.reverse, twin, Fin.sum_univ_succ]

/-- Worst relative second moment of one conditional-weight rule on the twins. -/
def twinLoss (x y z : ℝ) : ℝ :=
  max (twin.conditional x y z / twin.oracle)
    (twin.reverse.conditional x y z / twin.reverse.oracle)

/-- A fair endpoint coin minimizes worst-case loss for conditional weighting.
Only nonnegativity of the middle weight is needed for the lower bound. -/
theorem twin_minimax :
    twinLoss (1 / 2) 0 (1 / 2) = 473 / 32 ∧
    ∀ x y z : ℝ, 0 ≤ y → x + y + z = 1 → 473 / 32 ≤ twinLoss x y z := by
  have h := twin_moments
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨hl, hm, hr⟩, hl', hm', hr'⟩ := h
  norm_num [twinLoss, Path.conditional, Path.oracle, hl, hm, hr, hl', hm', hr']
  intro x y z hy hsum
  by_contra! h
  linarith only [hy, hsum, h.1, h.2]

end

end JoinOrder.Wave16.WanderMixture

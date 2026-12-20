import JoinOrder.Model
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hidden pivot: seed-normalized endpoint game

There are `r = 2t + 1` ordinary labels, each high (`H`) or low (`1/H`), and a
pivot of multiplier `H^r` or `H^(-r)`. After the fixed seed `d = H^(-r-1)` has been
moved first, dividing by its multiplier leaves a paid initial term `1`.
A plan specifies the ordinary permutation and how many labels precede the pivot.
The adversary fixes the high set and the pivot *before* the permutation is drawn.

The ordered field can be `ℚ` or `ℝ`. This file works directly with prefix
exponents and observed endpoint labels. The reduction from star trees,
seed exchange, inactive floors and continuous interpolation are external.
-/

namespace JoinOrder.Wave12.Pivot

open Finset

abbrev r (t : ℕ) := 2 * t + 1
abbrev Order (t : ℕ) := Equiv.Perm (Fin (r t))
abbrev High (t : ℕ) := Finset (Fin (r t))
abbrev Plan (t : ℕ) := Order t × Fin (r t + 1)

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def height (t : ℕ) : F := (r t).choose t

variable {t : ℕ}

private theorem size_le_height (t : ℕ) : (r t : F) ≤ height F t := by
  have h := Nat.choose_le_middle 1 (r t)
  rw [Nat.choose_one_right, show r t / 2 = t by unfold r; omega] at h
  unfold height
  exact_mod_cast h

private theorem two_le_height (ht : 1 ≤ t) : 2 ≤ height F t := by
  refine le_trans ?_ (size_le_height F t)
  exact_mod_cast (show 2 ≤ r t by unfold r; omega)

private theorem height_pos (t : ℕ) : 0 < height F t := by
  apply lt_of_lt_of_le _ (size_le_height F t)
  unfold r
  positivity

/-- Labels in the first `k` positions of the ordinary order. -/
def firstSet (σ : Order t) (k : ℕ) : High t :=
  (univ.filter fun i : Fin (r t) => i.val < k).map σ.toEmbedding

def seen (A : High t) (σ : Order t) (k : ℕ) := (firstSet σ k ∩ A).card

private theorem first_card (σ : Order t) {k : ℕ} (hk : k ≤ r t) :
    (firstSet σ k).card = k := by
  rw [firstSet, card_map, Fin.card_filter_val_lt, min_eq_right hk]

private theorem seen_le (A : High t) (σ : Order t) {k : ℕ} (hk : k ≤ r t) :
    seen A σ k ≤ k :=
  (card_le_card inter_subset_left).trans_eq (first_card σ hk)

private theorem seen_full (A : High t) (σ : Order t) : seen A σ (r t) = A.card := by
  have hall : firstSet σ (r t) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [first_card σ le_rfl]
  simp [seen, hall]

/-- Pre-pivot payment at `k` ordinary labels, including the seed at `k = 0`. -/
def beforePay (A : High t) (σ : Order t) (k : ℕ) : F :=
  height F t ^ (2 * (seen A σ k : ℤ) - k)

/-- Post-pivot payment at `k` ordinary labels, including the root at `k = r`. -/
def afterPay (A : High t) (b : Bool) (σ : Order t) (k : ℕ) : F :=
  height F t ^ (2 * (seen A σ k : ℤ) - k + if b then (r t : ℤ) else -(r t : ℤ))

/-- The suffix sum runs backwards: `i` is the number of unprocessed ordinary labels. -/
def bill (A : High t) (b : Bool) (σ : Order t) (j : ℕ) : F :=
  (∑ k ∈ range (j + 1), beforePay F A σ k) +
    ∑ i ∈ range (r t + 1 - j), afterPay F A b σ (r t - i)

def optimum (A : High t) (b : Bool) : F :=
  univ.inf' univ_nonempty (fun p : Plan t => bill F A b p.1 p.2)

private theorem before_pos (A : High t) (σ : Order t) (k : ℕ) : 0 < beforePay F A σ k :=
  zpow_pos (height_pos F t) _

private theorem after_pos (A : High t) (b : Bool) (σ : Order t) (k : ℕ) :
    0 < afterPay F A b σ k := zpow_pos (height_pos F t) _

private theorem before_le_bill (A : High t) (b : Bool) (σ : Order t) {j k : ℕ}
    (hk : k ≤ j) : beforePay F A σ k ≤ bill F A b σ j := by
  unfold bill
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ => (after_pos F A b σ _).le)
  exact single_le_sum (fun i _ => (before_pos F A σ i).le) (mem_range.mpr (Nat.lt_succ_of_le hk))

private theorem after_le_bill (A : High t) (b : Bool) (σ : Order t) {j i : ℕ}
    (hi : i < r t + 1 - j) : afterPay F A b σ (r t - i) ≤ bill F A b σ j := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun k _ => (before_pos F A σ k).le) ?_
  exact single_le_sum (f := fun i => afterPay F A b σ (r t - i))
    (fun i _ => (after_pos F A b σ _).le) (mem_range.mpr hi)

private theorem seed_le_opt (A : High t) (b : Bool) : 1 ≤ optimum F A b := by
  apply le_inf'
  intro p _
  have h := before_le_bill F A b p.1 (Nat.zero_le p.2.val)
  simpa [beforePay, Nat.eq_zero_of_le_zero (seen_le A p.1 (Nat.zero_le _))] using h

private theorem root_le_opt (A : High t) :
    height F t ^ (2 * (A.card : ℤ)) ≤ optimum F A true := by
  apply le_inf'
  intro p _
  have h := after_le_bill F A true p.1 (j := p.2.val) (i := 0) (by omega)
  simpa [afterPay, seen_full] using h

private theorem twice_prev (ht : 1 ≤ t) (z : ℤ) :
    2 * height F t ^ (z - 1) ≤ height F t ^ z := by
  have hp := height_pos F t
  refine (mul_le_mul_of_nonneg_right (two_le_height F ht) (zpow_pos hp (z - 1)).le).trans_eq ?_
  rw [zpow_sub₀ hp.ne', zpow_one, mul_div_cancel₀ _ hp.ne']

private theorem geometric (ht : 1 ≤ t) (z : ℤ) (n : ℕ) :
    (∑ i ∈ range n, height F t ^ (z - (i : ℤ))) ≤ 2 * height F t ^ z := by
  have hp := height_pos F t
  induction n generalizing z with
  | zero =>
    rw [range_zero, sum_empty]
    exact mul_nonneg (by norm_num) (zpow_pos hp z).le
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero,
      show ∀ i : ℤ, z - (i + 1) = z - 1 - i by intros; omega]
    linarith only [ih (z - 1), twice_prev F ht z]

private theorem geometric_up (ht : 1 ≤ t) :
    (∑ i ∈ range (t + 1), height F t ^ i) ≤ 2 * height F t ^ t := by
  rw [← sum_range_reflect]
  refine le_trans ?_ (by simpa using geometric F ht (t : ℤ) (t + 1))
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [← zpow_natCast]
  exact le_of_eq (congrArg (fun z : ℤ => height F t ^ z) (by omega))

/-! ## Static mixtures: two opposing corners -/

private theorem all_seen (σ : Order t) {k : ℕ} (hk : k ≤ r t) :
    seen univ σ k = k := by simp [seen, first_card σ hk]

private theorem high_comparator (ht : 1 ≤ t) : optimum F (t := t) univ false ≤ 3 := by
  let σ : Order t := 1
  have h := inf'_le (s := univ) (fun p : Plan t => bill F univ false p.1 p.2)
    (mem_univ (σ, ⟨0, by omega⟩))
  refine h.trans ?_
  change bill F univ false σ 0 ≤ 3
  have hgeom : (∑ i ∈ range (r t + 1), afterPay F univ false σ (r t - i)) ≤ 2 := by
    have hg := geometric F ht 0 (r t + 1)
    rw [zpow_zero, mul_one] at hg
    refine le_trans ?_ hg
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    simp only [afterPay, all_seen σ (Nat.sub_le _ _), Bool.false_eq_true, ↓reduceIte]
    exact le_of_eq (congrArg (fun z : ℤ => height F t ^ z) (by omega))
  simp [bill, beforePay, all_seen]
  linarith only [hgeom]

private theorem low_comparator (ht : 1 ≤ t) : optimum F (t := t) ∅ true ≤ 3 := by
  let σ : Order t := 1
  have h := inf'_le (s := univ) (fun p : Plan t => bill F ∅ true p.1 p.2)
    (mem_univ (σ, ⟨r t, by omega⟩))
  refine h.trans ?_
  change bill F ∅ true σ (r t) ≤ 3
  have hgeom : (∑ k ∈ range (r t + 1), beforePay F ∅ σ k) ≤ 2 := by
    simpa [beforePay, seen] using geometric F ht 0 (r t + 1)
  have hr : afterPay F ∅ true σ (r t) = 1 := by simp [afterPay, seen]
  rw [bill, show r t + 1 - r t = 1 by omega, sum_range_one, Nat.sub_zero, hr]
  linarith only [hgeom]

private theorem placement (ht : 1 ≤ t) (p : Plan t) :
    height F t ^ (t + 1) ≤ bill F univ false p.1 p.2 ∨
    height F t ^ (t + 1) ≤ bill F ∅ true p.1 p.2 := by
  have hh : 1 ≤ height F t := by linarith only [two_le_height F ht]
  rcases le_or_gt p.2.val t with hearly | hlate
  · right
    have h := after_le_bill F ∅ true p.1 (j := p.2.val) (i := r t - p.2.val) (by omega)
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ p.2.isLt)] at h
    refine le_trans ?_ h
    rw [← zpow_natCast]
    simp only [afterPay, seen, inter_empty, card_empty, Nat.cast_zero, mul_zero, ↓reduceIte]
    apply zpow_le_zpow_right₀ hh
    unfold r
    omega
  · left
    refine le_trans ?_ (before_le_bill F univ false p.1 (k := t + 1) (j := p.2.val) hlate)
    rw [beforePay, all_seen p.1 (show t + 1 ≤ r t by unfold r; omega), ← zpow_natCast]
    exact le_of_eq (congrArg (fun z : ℤ => height F t ^ z) (by omega))

def staticCost (w : Plan t → F) (A : High t) (b : Bool) : F :=
  ∑ p, w p * (bill F A b p.1 p.2 / optimum F A b)

private theorem ratio_nonneg (A : High t) (b : Bool) (p : Plan t) :
    0 ≤ bill F A b p.1 p.2 / optimum F A b := by
  have h := seed_le_opt F A b
  exact div_nonneg ((before_pos F A p.1 0).le.trans (before_le_bill F A b p.1 (Nat.zero_le _)))
    (zero_le_one.trans h)

/-- A fixed mixture pays on one of two corners. We average the complementary
early/late pivot events before taking the maximum, so the coins stay private. -/
theorem static_lower (ht : 1 ≤ t) (w : Plan t → F) (hw : ∀ p, 0 ≤ w p)
    (hm : ∑ p, w p = 1) :
    height F t ^ (t + 1) / 6 ≤ max (staticCost F w univ false) (staticCost F w ∅ true) := by
  have hcost (A : High t) (b : Bool) (h : optimum F A b ≤ 3) (p : Plan t) :
      bill F A b p.1 p.2 ≤ 3 * (bill F A b p.1 p.2 / optimum F A b) := by
    have hp := lt_of_lt_of_le zero_lt_one (seed_le_opt F A b)
    calc
      _ = optimum F A b * (bill F A b p.1 p.2 / optimum F A b) := (mul_div_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h (ratio_nonneg F A b p)
  have hsum : height F t ^ (t + 1) ≤
      3 * staticCost F w univ false + 3 * staticCost F w ∅ true := by
    calc
      _ = ∑ p, w p * height F t ^ (t + 1) := by rw [← sum_mul, hm, one_mul]
      _ ≤ _ := by
        rw [staticCost, staticCost, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro p _
        rw [mul_left_comm 3, mul_left_comm 3, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hw p)
        rcases placement F ht p with h | h
        · exact le_add_of_le_of_nonneg (h.trans (hcost _ _ (high_comparator F ht) p))
            (mul_nonneg (by norm_num) (ratio_nonneg F _ _ p))
        · exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (ratio_nonneg F _ _ p))
            (h.trans (hcost _ _ (low_comparator F ht) p))
  linarith only [hsum, le_max_left (staticCost F w univ false) (staticCost F w ∅ true),
    le_max_right (staticCost F w univ false) (staticCost F w ∅ true)]

/-! ## Uniform permutation: only one exceptional high set -/

def hit (A : High t) (σ : Order t) : F := if firstSet σ t = A then 1 else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem hit_sum_eq (A B : High t) (h : A.card = B.card) :
    ∑ σ, hit F A σ = ∑ σ, hit F B σ := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq A B h
  apply sum_equiv (Equiv.mulLeft e) (by simp)
  intro σ _
  have hmap : firstSet (e * σ) t = (firstSet σ t).map e.toEmbedding := by
    rw [firstSet, firstSet, map_map]
    rfl
  change hit F A σ = hit F B (e * σ)
  simp only [hit, hmap, ← he, (map_injective e.toEmbedding).eq_iff]

/-- Uniform orders hit a fixed input with probability at most `1/H`.
The fibers at all `t`-subsets are equinumerous by relabeling. -/
theorem exceptional_mass (A : High t) :
    (∑ σ, hit F A σ) / (Fintype.card (Order t) : F) ≤ 1 / height F t := by
  have hn : (0 : F) < Fintype.card (Order t) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hn (height_pos F t), one_mul, mul_comm]
  have hc (σ : Order t) : (firstSet σ t).card = t := first_card σ (by unfold r; omega)
  by_cases ha : A.card = t
  · let sets := (univ : High t).powersetCard t
    have hsize : (sets.card : F) = height F t := by simp [sets, height]
    apply le_of_eq
    calc
      _ = ∑ _B ∈ sets, ∑ σ, hit F A σ := by rw [sum_const, nsmul_eq_mul, hsize]
      _ = ∑ B ∈ sets, ∑ σ, hit F B σ := by
        apply sum_congr rfl
        intro B hB
        exact hit_sum_eq F A B (ha.trans (mem_powersetCard.mp hB).2.symm)
      _ = (Fintype.card (Order t) : F) := by
        rw [sum_comm]
        have hmem (σ : Order t) : firstSet σ t ∈ sets :=
          mem_powersetCard.mpr ⟨subset_univ _, hc σ⟩
        simp [hit, hmem]
  · have hne (σ : Order t) : firstSet σ t ≠ A := fun he => ha (he ▸ hc σ)
    simp [hit, hne]

/-! ## The adaptive rule: stop on the `t`-th high or at exhaustion -/

private def stops (A : High t) (σ : Order t) : Finset ℕ :=
  (range (r t + 1)).filter fun k => k = r t ∨ t ≤ seen A σ k

private theorem stops_nonempty (A : High t) (σ : Order t) : (stops A σ).Nonempty :=
  ⟨r t, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩

def stop (A : High t) (σ : Order t) : ℕ := (stops A σ).min' (stops_nonempty A σ)

private theorem stop_spec (A : High t) (σ : Order t) :
    t ≤ stop A σ ∧ stop A σ ≤ r t ∧ (stop A σ = r t ∨ t ≤ seen A σ (stop A σ)) := by
  have hm : stop A σ ∈ stops A σ := min'_mem _ _
  obtain ⟨hk, hs⟩ := mem_filter.mp hm
  have hle := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨?_, hle, hs⟩
  rcases hs with he | hs
  · rw [he]; unfold r; omega
  · exact hs.trans (seen_le A σ hle)

private theorem first_mono (σ : Order t) {i j : ℕ} (h : i ≤ j) :
    firstSet σ i ⊆ firstSet σ j := by
  apply map_subset_map.mpr
  intro x hx
  obtain ⟨hx, hlt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, hlt.trans_le h⟩

private theorem seen_step (A : High t) (σ : Order t) {k : ℕ} (hk : k + 1 ≤ r t) :
    seen A σ (k + 1) ≤ seen A σ k + 1 := by
  have hs : firstSet σ k ⊆ firstSet σ (k + 1) := first_mono σ (Nat.le_succ k)
  have h := card_le_card (union_subset_union hs (Subset.refl A))
  have h₀ := card_union_add_card_inter (firstSet σ k) A
  have h₁ := card_union_add_card_inter (firstSet σ (k + 1)) A
  rw [first_card σ (Nat.le_of_succ_le hk)] at h₀
  rw [first_card σ hk] at h₁
  unfold seen
  omega

private theorem seen_before_stop (A : High t) (σ : Order t) {k : ℕ} (hk : k ≤ stop A σ) :
    seen A σ k ≤ t := by
  cases k with
  | zero => exact (seen_le A σ (Nat.zero_le _)).trans (Nat.zero_le _)
  | succ k =>
    have hr := hk.trans (stop_spec A σ).2.1
    have hlt : seen A σ k < t := by
      by_contra! h
      have hm : k ∈ stops A σ := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr h⟩
      have : stop A σ ≤ k := min'_le _ _ hm
      omega
    exact (seen_step A σ hr).trans hlt

private theorem extra_high (A : High t) (σ : Order t) (hs : stop A σ = t)
    (hne : firstSet σ t ≠ A) : t + 1 ≤ A.card := by
  have h := (stop_spec A σ).2.2
  rw [hs] at h
  have hseen : t ≤ seen A σ t := h.resolve_left (by unfold r; omega)
  by_contra! hsmall
  have he : firstSet σ t ∩ A = A :=
    eq_of_subset_of_card_le inter_subset_right ((Nat.le_of_lt_succ hsmall).trans hseen)
  have hf : firstSet σ t ∩ A = firstSet σ t := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [first_card σ (by unfold r; omega : t ≤ r t)]
    exact hseen
  exact hne (hf.symm.trans he)

/-! ## Charging the two sides of the pivot -/

private theorem pre_bound (ht : 1 ≤ t) (A : High t) (σ : Order t) :
    (∑ k ∈ range (stop A σ + 1), beforePay F A σ k) ≤ 3 * height F t ^ t := by
  have hH : 1 ≤ height F t := by linarith only [two_le_height F ht]
  obtain ⟨hl, hr, _⟩ := stop_spec A σ
  have h₁ : (∑ k ∈ range (t + 1), beforePay F A σ k) ≤ 2 * height F t ^ t := by
    refine le_trans ?_ (geometric_up F ht)
    apply sum_le_sum
    intro k hk
    have := mem_range.mp hk
    have h := seen_le A σ (show k ≤ r t by omega)
    rw [beforePay, ← zpow_natCast]
    exact zpow_le_zpow_right₀ hH (by omega)
  have h₂ : (∑ i ∈ range (stop A σ - t), beforePay F A σ (t + 1 + i)) ≤ height F t ^ t := by
    have h := twice_prev F ht (t : ℤ)
    rw [zpow_natCast] at h
    refine le_trans ?_ ((geometric F ht ((t : ℤ) - 1) (stop A σ - t)).trans h)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have hc := seen_before_stop A σ (show t + 1 + i ≤ stop A σ by omega)
    exact zpow_le_zpow_right₀ hH (by omega)
  rw [show stop A σ + 1 = t + 1 + (stop A σ - t) by omega, sum_range_add]
  linarith only [h₁, h₂]

private theorem low_post (ht : 1 ≤ t) (A : High t) (σ : Order t) :
    (∑ i ∈ range (r t + 1 - stop A σ), afterPay F A false σ (r t - i)) ≤
      2 * height F t ^ t := by
  have hH : 1 ≤ height F t := by linarith only [two_le_height F ht]
  calc
    _ ≤ ∑ _i ∈ range (r t + 1 - stop A σ), (1 : F) := by
      apply sum_le_sum
      intro i _
      have h := seen_le A σ (Nat.sub_le (r t) i)
      simp only [afterPay, Bool.false_eq_true, ↓reduceIte]
      exact zpow_le_one_of_nonpos₀ hH (by omega)
    _ ≤ ((r t + 1 : ℕ) : F) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le (r t + 1) (stop A σ)
    _ ≤ _ := by
      have h := pow_le_pow_right₀ hH ht
      rw [pow_one] at h
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h, hH, size_le_height F t]

private theorem high_charge (ht : 1 ≤ t) (A : High t) (σ : Order t) (i : ℕ) :
    afterPay F A true σ (r t - i) ≤ optimum F A true * height F t ^ i := by
  have hH : 1 ≤ height F t := by linarith only [two_le_height F ht]
  have hc : seen A σ (r t - i) ≤ A.card := card_le_card inter_subset_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (root_le_opt F A)
    (pow_nonneg (height_pos F t).le i))
  rw [afterPay, ← zpow_natCast, ← zpow_add₀ (height_pos F t).ne']
  simp only [↓reduceIte]
  exact zpow_le_zpow_right₀ hH (by omega)

private theorem critical_charge (ht : 1 ≤ t) (A : High t) (σ : Order t)
    (hs : stop A σ = t) :
    afterPay F A true σ (r t - (t + 1)) ≤
      optimum F A true * (height F t ^ t + hit F A σ * height F t ^ (t + 1)) := by
  have hp := height_pos F t
  by_cases he : firstSet σ t = A
  · simp only [hit, he, ↓reduceIte, one_mul]
    refine (high_charge F ht A σ (t + 1)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hp.le _))
      (zero_le_one.trans (seed_le_opt F A true))
  simp only [hit, he, ↓reduceIte, zero_mul, add_zero]
  have hH : 1 ≤ height F t := by linarith only [two_le_height F ht]
  have h := extra_high A σ hs he
  have hc := seen_le A σ (Nat.sub_le (r t) (t + 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (root_le_opt F A) (pow_nonneg hp.le t))
  rw [afterPay, ← zpow_natCast, ← zpow_add₀ hp.ne']
  simp only [↓reduceIte]
  apply zpow_le_zpow_right₀ hH
  unfold r at hc ⊢
  omega

private theorem hit_nonneg (A : High t) (σ : Order t) : 0 ≤ hit F A σ := by
  unfold hit
  split <;> norm_num

private theorem high_post (ht : 1 ≤ t) (A : High t) (σ : Order t) :
    (∑ i ∈ range (r t + 1 - stop A σ), afterPay F A true σ (r t - i)) ≤
      optimum F A true * (3 * height F t ^ t + hit F A σ * height F t ^ (t + 1)) := by
  have ho := zero_le_one.trans (seed_le_opt F A true)
  have htail : (∑ i ∈ range (t + 1), afterPay F A true σ (r t - i)) ≤
      optimum F A true * (2 * height F t ^ t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_up F ht) ho)
    rw [mul_sum]
    exact sum_le_sum fun i _ => high_charge F ht A σ i
  rcases (stop_spec A σ).1.eq_or_lt with he | hl
  · rw [← he, show r t + 1 - t = t + 1 + 1 by unfold r; omega, sum_range_succ]
    linarith only [htail, critical_charge F ht A σ he.symm]
  · have hs : r t + 1 - stop A σ ≤ t + 1 := by unfold r; omega
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hs)
      (fun i _ _ => (after_pos F A true σ _).le)) (htail.trans ?_)
    apply mul_le_mul_of_nonneg_left _ ho
    have hp := height_pos F t
    linarith only [pow_nonneg hp.le t, mul_nonneg (hit_nonneg F A σ) (pow_nonneg hp.le (t + 1))]

private theorem run_bound (ht : 1 ≤ t) (A : High t) (b : Bool) (σ : Order t) :
    bill F A b σ (stop A σ) / optimum F A b ≤
      6 * height F t ^ t + hit F A σ * height F t ^ (t + 1) := by
  have ho := seed_le_opt F A b
  have hp := height_pos F t
  have hpre := pre_bound F ht A σ
  have hs := mul_le_mul_of_nonneg_right ho (pow_nonneg hp.le t)
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one ho), bill]
  cases b with
  | false =>
    have h := mul_nonneg (mul_nonneg (hit_nonneg F A σ) (pow_nonneg hp.le (t + 1)))
      (zero_le_one.trans ho)
    linarith only [hpre, low_post F ht A σ, hs, h, pow_nonneg hp.le t]
  | true => linarith only [hpre, high_post F ht A σ, hs]

/-- Expected ratio for the uniform order with the threshold insertion rule. -/
def adaptiveCost (A : High t) (b : Bool) : F :=
  (∑ σ, bill F A b σ (stop A σ) / optimum F A b) / (Fintype.card (Order t) : F)

/-- Pointwise in the obliviously fixed endpoint. The only possible excess over
the `6 H^t` budget is a single `H^(t+1)` charge on an event of mass at most `1/H`. -/
theorem adaptive_upper (ht : 1 ≤ t) (A : High t) (b : Bool) :
    adaptiveCost F A b ≤ 7 * height F t ^ t := by
  have hn : (0 : F) < Fintype.card (Order t) := by exact_mod_cast Fintype.card_pos
  have hp := height_pos F t
  have hm := (div_le_div_iff₀ hn hp).mp (exceptional_mass F A)
  rw [one_mul] at hm
  rw [adaptiveCost, div_le_iff₀ hn]
  calc
    _ ≤ ∑ σ, (6 * height F t ^ t + hit F A σ * height F t ^ (t + 1)) :=
      sum_le_sum fun σ _ => run_bound F ht A b σ
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le t)]

/-! ## Admissibility and minimax risk -/

/-- The `(k+1)`-st action after the seed. `none` is the pivot. -/
def action (p : Plan t) (k : Fin (r t + 1)) : Option (Fin (r t)) :=
  if h : k.val < p.2.val then some (p.1 ⟨k.val, by omega⟩)
  else if h : p.2.val < k.val then some (p.1 ⟨k.val - 1, by omega⟩)
  else none

/-- Once private coins are fixed, every input determines a plan. The next action
must be unchanged on every other input agreeing on the labels revealed so far.
Exactly one of the first `k` actions was the pivot iff its position was `< k`. -/
def Causal (π : High t → Bool → Plan t) : Prop :=
  ∀ (A : High t) (b : Bool) (A' : High t) (b' : Bool) (k : Fin (r t + 1)),
    let p := π A b
    let n := if p.2.val < k.val then k.val - 1 else k.val
    firstSet p.1 n ∩ A = firstSet p.1 n ∩ A' →
    (p.2.val < k.val → b = b') → action p k = action (π A' b') k

def threshold (σ : Order t) (A : High t) (_ : Bool) : Plan t :=
  (σ, ⟨stop A σ, Nat.lt_succ_of_le (stop_spec A σ).2.1⟩)

private theorem stop_transfer {A B : High t} {σ : Order t} {n : ℕ}
    (hag : firstSet σ n ∩ A = firstSet σ n ∩ B) (hs : stop A σ ≤ n) :
    stop B σ ≤ stop A σ := by
  have hsub := first_mono σ hs
  have he : seen A σ (stop A σ) = seen B σ (stop A σ) := by
    unfold seen
    rw [← inter_eq_left.mpr hsub, inter_assoc, hag, ← inter_assoc, inter_eq_left.mpr hsub]
  obtain ⟨_, hr, hc⟩ := stop_spec A σ
  rw [he] at hc
  apply min'_le
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr), hc⟩

private theorem stop_prefix {A B : High t} {σ : Order t} {n : ℕ}
    (hag : firstSet σ n ∩ A = firstSet σ n ∩ B) :
    stop A σ = stop B σ ∨ (n < stop A σ ∧ n < stop B σ) := by
  have ha := stop_transfer hag
  have hb := stop_transfer hag.symm
  omega

/-- The minimum defining `stop` needs no look-ahead. -/
theorem threshold_causal (σ : Order t) : Causal (threshold σ) := by
  intro A b B c k
  simp only [threshold]
  intro hag _
  have h : stop A σ = stop B σ ∨ (k.val < stop A σ ∧ k.val < stop B σ) := by
    by_cases hk : stop A σ < k.val
    · simp only [hk, ↓reduceIte] at hag
      have hp := stop_prefix hag
      omega
    · simp only [hk, ↓reduceIte] at hag
      exact stop_prefix hag
  rcases h with he | ⟨ha, hb⟩
  · exact congrArg (fun p : Plan t => action p k) (Prod.ext rfl (Fin.ext he))
  · simp [action, ha, hb]

/-- Upper bounds attained by a fixed mixture against all endpoint scenarios. -/
def staticRisks (t : ℕ) : Set F :=
  {x | ∃ w : Plan t → F, (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧
    ∀ A b, staticCost F w A b ≤ x}

/-- Finite private lotteries over deterministic, history-consistent policies. -/
def feedbackRisks (t : ℕ) : Set F :=
  {x | ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → F) (π : Ω → High t → Bool → Plan t),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Causal (π i)) ∧
    ∀ A b, (∑ i, w i * (bill F A b (π i A b).1 (π i A b).2 / optimum F A b)) ≤ x}

private theorem feedback_upper (ht : 1 ≤ t) : 7 * height F t ^ t ∈ feedbackRisks F t := by
  have hn : (0 : F) < Fintype.card (Order t) := by exact_mod_cast Fintype.card_pos
  refine ⟨Order t, inferInstance, fun _ => (Fintype.card (Order t) : F)⁻¹, threshold,
    fun _ => (inv_pos.mpr hn).le, ?_, threshold_causal, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  · intro A b
    have h := adaptive_upper F ht A b
    rw [adaptiveCost, div_eq_inv_mul] at h
    rw [← mul_sum]
    exact h

private theorem feedback_pos {B : F} (hB : IsGLB (feedbackRisks F t) B) : 0 < B := by
  refine lt_of_lt_of_le zero_lt_one (hB.2 ?_)
  rintro x ⟨Ω, hΩ, w, π, hw, hm, _, hx⟩
  refine le_trans ?_ (hx ∅ false)
  rw [← hm]
  apply sum_le_sum
  intro i _
  have ho := lt_of_lt_of_le zero_lt_one (seed_le_opt F (t := t) ∅ false)
  apply le_mul_of_one_le_right (hw i)
  rw [one_le_div ho]
  exact inf'_le (fun p : Plan t => bill F ∅ false p.1 p.2) (mem_univ (π i ∅ false))

/-- Arithmetic transfer, also usable when the two estimates are lifted to a box. -/
theorem separation_of_bounds (t : ℕ) {R B : F} (hB : 0 < B)
    (hstatic : height F t ^ (t + 1) / 6 ≤ R) (hadaptive : B ≤ 7 * height F t ^ t) :
    (1 / 42 : F) * height F t ≤ R / B := by
  rw [le_div_iff₀ hB]
  rw [pow_succ] at hstatic
  linarith only [hstatic, mul_le_mul_of_nonneg_left hadaptive (height_pos F t).le]

/-- Seed-normalized endpoint separation. The hypotheses are `t ≥ 1` and the two
minimax definitions. No bound on a plan, exceptional event or risk is assumed. -/
theorem separation (ht : 1 ≤ t) {R B : F} (hR : IsGLB (staticRisks F t) R)
    (hB : IsGLB (feedbackRisks F t) B) :
    (1 / 42 : F) * ((2 * t + 1).choose t : F) ≤ R / B := by
  apply separation_of_bounds F t (feedback_pos F hB)
  · apply hR.2
    rintro x ⟨w, hw, hm, hx⟩
    exact (static_lower F ht w hw hm).trans (max_le (hx univ false) (hx ∅ true))
  · exact hB.1 (feedback_upper F ht)

end JoinOrder.Wave12.Pivot

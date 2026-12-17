import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Int.Interval

/-!
# Exact scale counts for maximum touch on a tree

A pendant contributes a positive rational product of powers of fixed rational bases.
The integer exponents need not be independent, nor do we require the bases to be prime.
The rank bound uses the rational span of the exponent columns; selecting coordinates
is only a counting argument, not an operation required of the memoization algorithm.
-/

namespace JoinOrder.TreeClsMT.Products

open Finset Module

variable {ι : Type*} {n L d : ℕ}

/-- Distinct products, including `1` for the empty subset. Indices distinguish equal factors. -/
def subsetProducts [Fintype ι] (q : ι → ℚ) : Finset ℚ :=
  univ.powerset.image fun s : Finset ι => ∏ i ∈ s, q i

/-- Rational column space of the integer exponent table. -/
def exponentSpan (e : ι → Fin n → ℤ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range fun i j => (e i j : ℚ))

/-- On a rational subspace of dimension `d`, some `d` coordinates determine the whole vector. -/
theorem exists_injective_projection (V : Submodule ℚ (Fin n → ℚ)) :
    ∃ p : Fin (finrank ℚ V) ↪ Fin n, Set.InjOn (fun x : Fin n → ℚ => x ∘ p) V := by
  let φ : Fin n → Dual ℚ V := fun j => (LinearMap.proj j).comp V.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ φ
  have htop : Submodule.span ℚ (Set.range (φ ∘ a)) = ⊤ := by
    rw [hspan]
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (Subtype.ext (funext fun j => h (φ j) ⟨j, rfl⟩))
  let _ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = finrank ℚ V :=
    (finrank_eq_card_basis (Basis.mk hli htop.ge)).symm.trans Subspace.dual_finrank_eq
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨a ∘ σ.symm, ha.comp σ.symm.injective⟩, ?_⟩
  intro x hx y hy hxy
  suffices (⟨x, hx⟩ : V) = ⟨y, hy⟩ from congrArg Subtype.val this
  apply (evalEquiv ℚ V).injective
  apply LinearMap.ext_on htop
  rintro _ ⟨i, rfl⟩
  change x (a i) = y (a i)
  have h : x (a (σ.symm (σ i))) = y (a (σ.symm (σ i))) := congrFun hxy (σ i)
  simpa using h

private theorem prod_eq_powers (q : ι → ℚ) (b : Fin n → ℚ) (e : ι → Fin n → ℤ)
    (hpos : ∀ i, 0 < q i) (hq : ∀ i, q i = ∏ j, b j ^ e i j) (s : Finset ι) :
    ∏ i ∈ s, q i = ∏ j, b j ^ ((∑ i ∈ s, e i) j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, hq i, ih, sum_insert hi, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    by_cases h : b j = 0
    · have he : e i j = 0 := by
        by_contra hn
        exact (hpos i).ne' ((hq i).trans (prod_eq_zero hj (by rw [h, zero_zpow _ hn])))
      simp [he]
    · exact (zpow_add₀ h _ _).symm

private theorem sum_mem_exponentSpan (e : ι → Fin n → ℤ) (s : Finset ι) :
    (fun j => ((∑ i ∈ s, e i) j : ℚ)) ∈ exponentSpan e := by
  have h : (fun j => ((∑ i ∈ s, e i) j : ℚ)) = ∑ i ∈ s, fun j => (e i j : ℚ) := by
    ext j
    simp [sum_apply]
  rw [h]
  exact (exponentSpan e).sum_mem fun i _ => Submodule.subset_span ⟨i, rfl⟩

variable [Fintype ι]

/-- Subset products of rational factors with exponent rank `d` number at most `(2L+1)^d`.
For prime valuations the bases are the primes occurring in the input; the bound on each
row is an explicit hypothesis, independent of how the input rationals are encoded. -/
theorem card_subsetProducts_le_rank (q : ι → ℚ) (b : Fin n → ℚ) (e : ι → Fin n → ℤ)
    (hpos : ∀ i, 0 < q i) (hq : ∀ i, q i = ∏ j, b j ^ e i j)
    (hL : ∀ j, ∑ i, (e i j).natAbs ≤ L) :
    (subsetProducts q).card ≤ (2 * L + 1) ^ finrank ℚ (exponentSpan e) := by
  let sums := univ.powerset.image fun s : Finset ι => ∑ i ∈ s, e i
  have hs : subsetProducts q = sums.image (fun z => ∏ j, b j ^ z j) := by
    unfold subsetProducts sums
    rw [image_image]
    exact image_congr fun s _ => prod_eq_powers q b e hpos hq s
  obtain ⟨p, hp⟩ := exists_injective_projection (exponentSpan e)
  let d := finrank ℚ (exponentSpan e)
  let box := Fintype.piFinset fun _ : Fin d => Icc (-(L : ℤ)) (L : ℤ)
  have hbox : box.card = (2 * L + 1) ^ d := by
    unfold box
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  rw [hs, ← hbox]
  refine card_image_le.trans (card_le_card_of_injOn (fun z => z ∘ p) ?_ ?_)
  · intro z hz
    obtain ⟨s, _, rfl⟩ := mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro j
    change (∑ i ∈ s, e i) (p j) ∈ Icc (-(L : ℤ)) (L : ℤ)
    rw [sum_apply, mem_Icc]
    have h : (∑ i ∈ s, e i (p j)).natAbs ≤ L :=
      (Int.natAbs_sum_le s _).trans ((sum_le_sum_of_subset (subset_univ s)).trans (hL (p j)))
    omega
  · intro x hx y hy hxy
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hy
    have h := hp (sum_mem_exponentSpan e s) (sum_mem_exponentSpan e t)
      (funext fun j => congrArg (Int.cast : ℤ → ℚ) (congrFun hxy j))
    exact funext fun j => Int.cast_injective (α := ℚ) (congrFun h j)

/-- In particular, `d` bases suffice, without any rank condition. -/
theorem card_subsetProducts_le (q : ι → ℚ) (b : Fin d → ℚ) (e : ι → Fin d → ℤ)
    (hpos : ∀ i, 0 < q i) (hq : ∀ i, q i = ∏ j, b j ^ e i j)
    (hL : ∀ j, ∑ i, (e i j).natAbs ≤ L) :
    (subsetProducts q).card ≤ (2 * L + 1) ^ d := by
  refine (card_subsetProducts_le_rank q b e hpos hq hL).trans (Nat.pow_le_pow_right (by omega) ?_)
  simpa using (exponentSpan e).finrank_le

variable {α : Type*} {k c B : ℕ}

/-- A core encoding determines all non-pendant factors (including dummy crossing edges).
Each remaining factor is the product over a subset of pendant indices. No independence
assumption between the subsets is needed for an upper bound. -/
def HasScaleEncoding (tuples : Finset (Fin k → ℚ)) (cores : Finset α)
    (core : α → Fin k → ℚ) (q : ι → ℚ) : Prop :=
  ∀ x ∈ tuples, ∃ a ∈ cores, ∀ j, ∃ s : Finset ι, x j = core a j * ∏ i ∈ s, q i

/-- Number of exact argument tuples at one structural state, in terms of the number
`P` of distinct pendant subset products. This counts values, not their representations. -/
theorem card_memo_le {tuples : Finset (Fin k → ℚ)} {cores : Finset α}
    {core : α → Fin k → ℚ} {q : ι → ℚ} (h : HasScaleEncoding tuples cores core q)
    (hB : cores.card ≤ B) (hk : k ≤ c + 1) :
    tuples.card ≤ B * (subsetProducts q).card ^ (c + 1) := by
  let choices := Fintype.piFinset fun _ : Fin k => subsetProducts q
  have hcover : tuples ⊆ image₂ (fun a v => core a * v) cores choices := by
    intro x hx
    obtain ⟨a, ha, hparts⟩ := h x hx
    choose s hs using hparts
    refine mem_image₂.mpr ⟨a, ha, fun j => ∏ i ∈ s j, q i, ?_, (funext hs).symm⟩
    exact Fintype.mem_piFinset.mpr fun j =>
      mem_image.mpr ⟨s j, mem_powerset.mpr (subset_univ _), rfl⟩
  have hpos : 0 < (subsetProducts q).card := by
    apply Finset.Nonempty.card_pos
    exact ⟨1, mem_image.mpr ⟨∅, mem_powerset.mpr (subset_univ _), prod_empty⟩⟩
  refine (card_le_card hcover).trans ((card_image₂_le _ _ _).trans (Nat.mul_le_mul hB ?_))
  unfold choices
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_right hpos hk

/-- The same memoization bound when the exponent columns have rational rank `d`. -/
theorem card_memo_le_rank {tuples : Finset (Fin k → ℚ)} {cores : Finset α}
    {core : α → Fin k → ℚ} {q : ι → ℚ} (h : HasScaleEncoding tuples cores core q)
    (hB : cores.card ≤ B) (hk : k ≤ c + 1) (b : Fin n → ℚ) (e : ι → Fin n → ℤ)
    (hpos : ∀ i, 0 < q i) (hq : ∀ i, q i = ∏ j, b j ^ e i j)
    (hL : ∀ j, ∑ i, (e i j).natAbs ≤ L) (hd : finrank ℚ (exponentSpan e) = d) :
    tuples.card ≤ B * ((2 * L + 1) ^ d) ^ (c + 1) := by
  rw [← hd]
  exact (card_memo_le h hB hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_subsetProducts_le_rank q b e hpos hq hL) _))

end JoinOrder.TreeClsMT.Products

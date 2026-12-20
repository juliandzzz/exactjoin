module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Prime-valuation rank of a cyclic family of rational multipliers -/

namespace JoinOrder.TreeClsHard

open Submodule

noncomputable section

/-- The rational vector of prime exponents of a multiplier. -/
def primeVector (x : ℚ) : {p : ℕ // Nat.Prime p} → ℚ :=
  fun p => (padicValRat p.val x : ℚ)

/-- Rational finrank of the span of the prime-valuation vectors of `Q`. -/
def valuationRank (Q : Set ℚ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (primeVector '' Q))

private theorem primeVector_zpow (g : ℚ) (k : ℤ) :
    primeVector (g ^ k) = (k : ℚ) • primeVector g := by
  funext p
  have : Fact p.val.Prime := ⟨p.property⟩
  simp only [primeVector, Pi.smul_apply, smul_eq_mul, padicValRat.zpow, Int.cast_mul]

private theorem primeVector_ne_zero {g : ℚ} (hg : 1 < g) : primeVector g ≠ 0 := by
  have hnum : 1 < g.num.natAbs := by
    have hlt : (g.den : ℤ) < g.num := by simpa [Rat.lt_iff] using hg
    have hpos := g.den_pos
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hnum.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hden : ¬p ∣ g.den := hp.coprime_iff_not_dvd.mp (g.reduced.of_dvd_left hd)
  intro h
  have he : (padicValRat p g : ℚ) = 0 := congrFun h ⟨p, hp⟩
  apply (dvd_iff_padicValNat_ne_zero (show g.num.natAbs ≠ 0 by omega)).mp hd
  simpa only [Int.cast_eq_zero, padicValRat_def, padicValInt,
    padicValNat.eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero, Nat.cast_eq_zero] using he

/-- A family of integral powers of `g > 1` spans exactly one valuation direction
as soon as it contains a multiplier greater than one. -/
theorem valuationRank_one (Q : Set ℚ) (g : ℚ) (hg : 1 < g)
    (hq : ∀ q ∈ Q, ∃ k : ℤ, q = g ^ k) (hne : ∃ q ∈ Q, 1 < q) :
    valuationRank Q = 1 := by
  have heq : span ℚ (primeVector '' Q) = span ℚ {primeVector g} := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨q, hmem, rfl⟩
      obtain ⟨k, rfl⟩ := hq q hmem
      exact mem_span_singleton.mpr ⟨(k : ℚ), (primeVector_zpow g k).symm⟩
    · obtain ⟨q, hmem, hgt⟩ := hne
      obtain ⟨k, rfl⟩ := hq q hmem
      have hk : k ≠ 0 := by
        rintro rfl
        simp at hgt
      have hu : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
      rw [← span_singleton_smul_eq hu (primeVector g), ← primeVector_zpow]
      exact span_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ hmem))
  rw [valuationRank, heq]
  exact finrank_span_singleton (primeVector_ne_zero hg)

end

end JoinOrder.TreeClsHard

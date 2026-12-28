import JoinOrderNext.TreeClsHardGap
import JoinOrderNext.TreeClsHardBits
import JoinOrderNext.TreeClsHardPigeon

namespace JoinOrder.TreeClsHard

open Finset StrongHardnessComplete QueryGraph
open scoped Classical
noncomputable section

/-- A small rational increment, including an explicit binary size budget. -/
structure Ratio (H : ℕ) where
  num : ℕ
  den : ℕ
  two : 2 ≤ den
  reduced : Nat.Coprime num den
  large : 1 < (num : ℚ) / den
  close : (num : ℚ) / den ≤ 1 + 1 / (H : ℚ)
  bits : num ≤ 2 ^ (16 * H + 2)

namespace Ratio
variable {H : ℕ} (r : Ratio H)

def value : ℚ := (r.num : ℚ) / r.den

def smooth : Prop :=
  ∃ i j : ℕ, (r.num = 2^i ∧ r.den = 3^j) ∨ (r.num = 3^j ∧ r.den = 2^i)

theorem den_pos : 0 < r.den := lt_of_lt_of_le (by decide : 0 < 2) r.two

theorem num_gt : r.den < r.num := by
  exact_mod_cast (one_lt_div (Nat.cast_pos.mpr r.den_pos)).mp r.large

theorem den_eq : r.value.den = r.den := by
  have h := Rat.den_div_eq_of_coprime (a := (r.num : ℤ)) (b := (r.den : ℤ))
    (by exact_mod_cast r.den_pos) (by simpa using r.reduced)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  exact Int.ofNat_inj.mp h

theorem le_two (hH : 1 ≤ H) : r.value ≤ 2 := by
  have h : (1 : ℚ) ≤ H := by exact_mod_cast hH
  exact r.close.trans (by linarith [(div_le_one₀ (by positivity : 0 < (H : ℚ))).mpr h])

def consecutive (H : ℕ) (hH : 2 ≤ H) : Ratio H where
  num := H + 1
  den := H
  two := hH
  reduced := Nat.coprime_self_add_left.mpr (by simp)
  large := (one_lt_div (by positivity)).mpr (by push_cast; linarith)
  close := by push_cast; rw [add_div, div_self (by positivity)]
  bits := (Nat.lt_two_pow_self (n := H)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem exists_smooth (H : ℕ) (hH : 1 ≤ H) : ∃ r : Ratio H, r.smooth := by
  obtain ⟨i, j, hi, hui, hj, huj, h⟩ := smooth_pigeonhole H hH
  have hc : Nat.Coprime (2^i) (3^j) := (by decide : Nat.Coprime 2 3).pow _ _
  have h2 : 2 ≤ 2^i := Nat.le_self_pow (by omega) _
  have h3 : 2 ≤ 3^j := le_trans (by decide : 2 ≤ 3) (Nat.le_self_pow (by omega) _)
  rcases h with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · refine ⟨⟨2^i, 3^j, h3, hc, by push_cast; exact hl, by push_cast; exact hu,
      Nat.pow_le_pow_right (by decide) (by omega)⟩, i, j, Or.inl ⟨rfl, rfl⟩⟩
  · have hb : 3^j ≤ 2^(16*H+2) := calc
      _ ≤ (2^2)^j := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*j) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨⟨3^j, 2^i, h2, hc.symm, by push_cast; exact hl, by push_cast; exact hu, hb⟩,
      i, j, Or.inr ⟨rfl, rfl⟩⟩

end Ratio

section Gadget
variable {s n : ℕ} (m : NMTSInstance n) (r : Ratio (height m s))

def amplitude : ℚ := (r.den : ℚ) ^ (mass (m.bases s) (m.steps s) + 1)

theorem amplitude_eq : amplitude m r =
    (r.value.den : ℚ) ^ (mass (m.bases s) (m.steps s) + 1) := by rw [r.den_eq]; rfl

theorem amplitude_pos : 0 < amplitude m r := pow_pos (Nat.cast_pos.mpr r.den_pos) _

theorem height_upper (hs : 0 < s) (hu : s ≤ n ^ 2) : height m s ≤ Unary.bound n m.B := by
  let v : V s (Leg n) := port ⟨0, hs⟩
  exact (Nat.le_add_right _ _).trans (((m.unary_bounds hs hu).base v).2)

theorem bound_primitive (hs : 0 < s) (hu : s ≤ n ^ 2) (v : V s (Leg n)) :
    let N := 2 ^ bitBudget (Unary.bound n m.B)
    let b := liftBase (m.bases s) r.value (amplitude m r) v
    let t := liftFactor (m.bases s) (m.steps s) r.value (amplitude m r) v
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ (k : ℚ) = b) ∧ (0 < t ∧ t ≤ 1 ∧ Small N t) := by
  have h₁ := weight_mass (m.bases s) (m.steps s) v
  have h₂ := mass_height m hs
  have h₃ := height_upper m hs hu
  exact primitive_bounds _ _ _ _ _ _ (r.den_pos.trans r.num_gt) r.two r.large
    (r.le_two (by omega)) (r.bits.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega) (by omega) (by omega)

theorem smooth_primitive (h : r.smooth) (v : V s (Leg n)) :
    smooth23 (liftBase (m.bases s) r.value (amplitude m r) v) ∧
    smooth23 (liftFactor (m.bases s) (m.steps s) r.value (amplitude m r) v) :=
  primitive_smooth _ _ _ _ _ (r.den_pos.trans r.num_gt) r.two h


/-- The factor `den^(Z+1)` also clears every denominator of the decision
cutoff except the half-unit. This argument does not require the gap to be large. -/
private theorem cap_formula :
    let R := Fintype.card (V s (Leg n)) - 1
    let Z := mass (m.bases s) (m.steps s)
    let A := m.additiveTarget s
    liftCap m s r.value (amplitude m r) =
      ((r.den ^ Z * (2 * R * r.den + (2 * A + 1) * (r.num - r.den)) : ℕ) : ℚ) / 2 := by
  have hq : 0 < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  dsimp only [liftCap, cap, amplitude, Ratio.value]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub r.num_gt.le,
    pow_succ]
  push_cast
  field_simp

private theorem cap_size (N Z R A p q : ℕ) (hz : Z ≤ N) (hr : R ≤ N) (ha : A ≤ N)
    (hp : p ≤ 2 ^ (16*N+2)) (hq : q ≤ p) :
    q ^ Z * (2 * R * q + (2 * A + 1) * (p - q)) ≤ 2 ^ bitBudget N := by
  let B := 2 ^ (16*N+2)
  have hb : 4*N + 1 ≤ B := le_trans (by omega : 4*N + 1 ≤ 16*N + 2) Nat.lt_two_pow_self.le
  calc
    _ ≤ B ^ N * (2 * N * B + (2 * N + 1) * B) := by
      have hB : 0 < B := by unfold B; positivity
      have h1 : q ≤ B := hq.trans hp
      have h2 : p - q ≤ B := (Nat.sub_le _ _).trans hp
      gcongr
    _ = B ^ N * ((4*N+1) * B) := by ring
    _ ≤ B ^ N * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = 2 ^ ((16*N+2)*(N+2)) := by rw [pow_mul, pow_add, sq]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold bitBudget; nlinarith)

private theorem small_fraction (c d N : ℕ) (hd : 0 < d) (hc : c ≤ N) (hb : d ≤ N) :
    Small N ((c : ℚ) / d) := by
  have h : (d : ℤ) ≠ 0 := by positivity
  rw [← Int.cast_natCast, ← Int.cast_natCast d, ← Rat.divInt_eq_div]
  have hn := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (c : ℤ) h)
  have hm := Int.natCast_dvd_natCast.mp (Rat.den_dvd (c : ℤ) d)
  rw [Int.natAbs_natCast] at hn
  refine ⟨?_, (Nat.le_of_dvd hd hm).trans hb⟩
  by_cases h0 : c = 0
  · subst c; simp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hn).trans hc

theorem cap_bits (hs : 0 < s) (hu : s ≤ n ^ 2) :
    Small (2 ^ bitBudget (Unary.bound n m.B)) (liftCap m s r.value (amplitude m r)) := by
  let N := Unary.bound n m.B
  let R := Fintype.card (V s (Leg n)) - 1
  let A := m.additiveTarget s
  let Z := mass (m.bases s) (m.steps s)
  have hh := height_upper m hs hu
  have hb := m.unary_bounds hs hu
  have hZ : Z ≤ N := (Nat.le_add_right _ _).trans ((mass_height m hs).trans hh)
  have hR : R ≤ N := (Nat.sub_le _ _).trans hb.vertices
  have hA : A ≤ N := by
    have := hb.accuracy
    unfold NMTSInstance.offset at this
    unfold A N
    omega
  have hB : r.num ≤ 2 ^ (16*N+2) := r.bits.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsiz := cap_size N Z R A r.num r.den hZ hR hA hB r.num_gt.le
  let c := r.den ^ Z * (2 * R * r.den + (2 * A + 1) * (r.num - r.den))
  have h2 : 2 ≤ 2 ^ bitBudget N := Nat.le_self_pow (by unfold bitBudget; positivity) _
  rw [cap_formula]
  change Small (2 ^ bitBudget N) ((c : ℚ) / 2)
  simpa only [Nat.cast_ofNat] using small_fraction c 2 _ (by decide) hsiz h2

end Gadget

end
end JoinOrder.TreeClsHard

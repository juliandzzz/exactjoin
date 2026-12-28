import JoinOrder.QueryGraph
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Local charges and positive rational factorized queries

Each undirected edge is stored once as its two-element support, exactly as in
`JoinOrder.QueryGraph`. The cap applies to edge factors, never to bases or outputs.
-/

namespace JoinOrder.CostEquivalence

open QueryGraph
noncomputable section

abbrev LocalCost := ℚ → ℚ → ℚ → ℝ

def SymmetricCost (c : LocalCost) : Prop := ∀ x y z, c x y z = c y x z

variable {R : Type*} [Fintype R] [DecidableEq R]

def planCost (c : LocalCost) (p : Problem R) : JoinTree R → ℝ
  | .leaf _ => 0
  | .join l r => c (p.card l.leafSet) (p.card r.leafSet) (p.card (l.leafSet ∪ r.leafSet)) +
      planCost c p l + planCost c p r

def Optimal (c : LocalCost) (p : Problem R) (t : JoinTree R) : Prop :=
  IsValidPlan p t ∧ ∀ s, IsValidPlan p s → planCost c p t ≤ planCost c p s

def SameOpt (c : LocalCost) (p : Problem R) : Prop :=
  ∀ t, Optimal c p t ↔ IsOptimalPlan p t

def SameRanking (c : LocalCost) (p : Problem R) : Prop :=
  ∀ t s, IsValidPlan p t → IsValidPlan p s →
    (planCost c p t ≤ planCost c p s ↔ COut p t ≤ COut p s)

def Factor (cap : Bool) (f : ℚ) : Prop := 0 < f ∧ (cap = true → f ≤ 1)

theorem Factor.one {cap : Bool} : Factor cap 1 := ⟨one_pos, fun _ => le_rfl⟩

theorem Factor.mul {cap : Bool} {f g : ℚ} (hf : Factor cap f) (hg : Factor cap g) :
    Factor cap (f*g) :=
  ⟨mul_pos hf.1 hg.1, fun h => (mul_le_of_le_one_left hg.1.le (hf.2 h)).trans (hg.2 h)⟩

theorem Factor.div {cap : Bool} {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : cap = true → a ≤ b) :
    Factor cap (a / b) := ⟨div_pos ha hb, fun hc => (div_le_one hb).mpr (h hc)⟩

def ValidTriple (cap : Bool) (x y z : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (cap = true → z ≤ x * y)

structure FactorizedProblem (cap : Bool) (R : Type*) [Fintype R] [DecidableEq R] where
  E : Finset (Finset R)
  b : R → ℚ
  f : Finset R → ℚ
  size : ∀ e ∈ E, e.card = 2
  base : ∀ x, 0 < b x
  factor : ∀ e ∈ E, Factor cap (f e)

def FactorizedProblem.problem {cap : Bool} (q : FactorizedProblem cap R) : Problem R where
  Adj x y := x ≠ y ∧ ({x, y} : Finset R) ∈ q.E
  card S := (∏ x ∈ S, q.b x) * ∏ e ∈ edgesIn q.E S, q.f e

abbrev Unrestricted (n : ℕ) := FactorizedProblem false (Fin n)
abbrev Capped (n : ℕ) := FactorizedProblem true (Fin n)

namespace FactorizedProblem

variable {cap : Bool} (q : FactorizedProblem cap R)

theorem adj_symm {x y : R} (h : q.problem.Adj x y) : q.problem.Adj y x :=
  ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩

theorem crossing_mem {x y : R} (h : CrossAdj q.problem x y) : ({x, y} : Finset R) ∈ q.E :=
  (h.elim id fun h => q.adj_symm h).2

theorem card_singleton (i : R) : q.problem.card {i} = q.b i := by
  simp [problem, edgesIn_singleton (E := q.E) (fun e he => (q.size e he).ge)]

end FactorizedProblem

def triangle : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
def path₃ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
def path₄ : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}

def left₃ : JoinTree (Fin 3) := .join (.join (.leaf 0) (.leaf 1)) (.leaf 2)
def right₃ : JoinTree (Fin 3) := .join (.leaf 0) (.join (.leaf 1) (.leaf 2))

def Tests {n : ℕ} (cap : Bool) (c : LocalCost) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ q : FactorizedProblem cap (Fin n), q.E = E → SameOpt c q.problem

/-- A path endpoint of base `x` with multiplier `p` has edge factor `p / x`. -/
def Step (cap : Bool) (x p : ℚ) : Prop :=
  0 < x ∧ 0 < p ∧ (cap = true → p ≤ x)

/-- Calibration by three-path rotations. -/
def Rotation (cap : Bool) (c : LocalCost) : Prop :=
  ∀ x y t p q : ℚ, 0 < y → Step cap x p → Step cap t q →
    (c x y (p*y) + c t (p*y) (p*q*y) ≤ c t y (q*y) + c x (q*y) (p*q*y) ↔ p ≤ q)

/-- The two outside linear plans tie for the minimum on this four-path. -/
def OutsideTie (cap : Bool) (c : LocalCost) : Prop :=
  ∀ x y w t p u q : ℚ, 0 < y → 0 < w → Step cap x p → Step cap t q →
    0 < u → (cap = true → u ≤ y*w) → p*y ≤ u → q*w ≤ u → p*u ≤ q*w →
    p*y + p*u = q*w + q*u →
    c x y (p*y) + c (p*y) w (p*u) + c t (p*u) (p*q*u) =
      c t w (q*w) + c y (q*w) (q*u) + c x (q*u) (p*q*u)

/-- Three-cycle comparison with two tied optimal cherries. -/
def TriangleTie (cap : Bool) (c : LocalCost) : Prop :=
  ∀ x y t u f : ℚ, ValidTriple cap x y u → ValidTriple cap t y u →
    Factor cap f → u ≤ x*t*f →
    c x y u + c t u (u*u*f/y) = c t y u + c x u (u*u*f/y)

/-- Difference of endpoint charges is independent of the current state. -/
def ConstantDiff (cap : Bool) (c : LocalCost) (J : ℚ → Prop) : Prop :=
  ∀ x t p y w : ℚ, Step cap x p → Step cap t p → J p → 0 < y → 0 < w →
    c x y (p*y) - c t y (p*y) = c x w (p*w) - c t w (p*w)

def gauge (P E : ℚ → ℝ) : LocalCost :=
  fun x y z => P x + P y - P z + E (z / (x*y))

def normalize (c : LocalCost) (P E : ℚ → ℝ) : LocalCost :=
  fun x y z => c x y z - gauge P E x y z

def Normalized (cap : Bool) (c : LocalCost) (J : ℚ → Prop) : Prop :=
  ∀ x p y : ℚ, Step cap x p → J p → 0 < y → c x y (p*y) = c p y (p*y)

end
end JoinOrder.CostEquivalence

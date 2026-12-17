module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Equal-factor frustration on the three-cherry comb

The reduced `B₆` grammar has `h = 3` adjacent spine pairs. Mask bits `1, 2, 4`
record which contracting leaves attach privately to their respective pairs.
Between the first merge and the root, any subset of the merged pairs’ remaining
leaves may attach. All others attach after the root. The three contracting
leaves have equal factors, so order within each stage has no effect.
Costs omit the common pair formation and filler terms of the lifted instance.
-/

namespace JoinOrder.TreeClsHard

def combBit : Fin 3 → Fin 8 := ![1, 2, 4]

def combX : Fin 3 → ℚ := ![3, 35 / 8, 3 / 10]
def combQ : ℚ := 1 / 4
def combD : ℚ := 1

/-- `false` selects `((12)3)`, `true` selects `(1(23))`. -/
def combPair (right : Bool) : Fin 8 := if right then 6 else 3

def combPairCard (right : Bool) : ℚ := if right then 7 / 2 else 5 / 4

/-- Both first-merge outputs are consistent with one root output. -/
theorem comb_parameters :
    0 < combQ ∧ combQ < 1 ∧ combPairCard false * combPairCard true = combX 1 * combD := by
  decide +kernel

/-- An intermediate mask may use only non-private leaves of the first merge. -/
def combValid (m : Fin 8) (right : Bool) (u : Fin 8) : Prop :=
  m &&& u = 0 ∧ u &&& combPair right = u

def combCount (m : Fin 8) : ℕ :=
  ∑ i : Fin 3, if m &&& combBit i = 0 then 0 else 1

/-- A join followed by `k` attachments costs `1 + q + ⋯ + q^k` times its output. -/
def combStage : ℕ → ℚ
  | 0 => 1
  | k + 1 => 1 + combQ * combStage k

def combCost (m : Fin 8) (right : Bool) (u : Fin 8) : ℚ :=
  let pre := ∑ i : Fin 3, if m &&& combBit i = 0 then 0 else combX i * combQ
  let mid := combPairCard right * combQ ^ combCount (m &&& combPair right)
  let done := combCount (m ||| u)
  let root := combD * combQ ^ done
  pre + mid * combStage (combCount u) + root * combStage (3 - done)

def combTable : Fin 8 → ℚ :=
  ![55 / 32, 39 / 32, 25 / 16, 2, 399 / 320, 389 / 320, 469 / 320, 161 / 80]

/-- Each entry is attained and is a lower bound across both skeletons and all timings. -/
theorem comb_pointwise_min : ∀ m : Fin 8,
    (∃ s u, combValid m s u ∧ combCost m s u = combTable m) ∧
    ∀ s u, combValid m s u → combTable m ≤ combCost m s u := by
  unfold combValid
  decide +kernel

/-- Each tooth has contexts of both strict marginal signs, even after minimization. -/
theorem comb_live : ∀ i : Fin 3,
    (∃ m : Fin 8, m &&& combBit i = 0 ∧ combTable (m ||| combBit i) < combTable m) ∧
    (∃ m : Fin 8, m &&& combBit i = 0 ∧ combTable m < combTable (m ||| combBit i)) := by
  decide +kernel

/-- Only mask `5` wins, with skeleton `((12)3)` and no intermediate attachment. -/
theorem comb_unique_optimum :
    combTable 5 = 389 / 320 ∧
    (∀ m : Fin 8, m ≠ 5 → combTable 5 < combTable m) ∧
    ∀ right u, combValid 5 right u →
      (combCost 5 right u = combTable 5 ↔ right = false ∧ u = 0) := by
  unfold combValid
  decide +kernel

def combMixed (f : Fin 8 → ℚ) (i j : Fin 3) (m : Fin 8) : ℚ :=
  f (m ||| combBit i ||| combBit j) - f (m ||| combBit i) - f (m ||| combBit j) + f m

/-- For each pair, the third bit is first absent and then present. -/
theorem comb_mixed_values :
    combMixed combTable 0 1 0 = 15 / 16 ∧ combMixed combTable 0 1 4 = 37 / 64 ∧
    combMixed combTable 0 2 0 = 15 / 32 ∧ combMixed combTable 0 2 2 = 7 / 64 ∧
    combMixed combTable 1 2 0 = 3 / 8 ∧ combMixed combTable 1 2 1 = 1 / 64 := by
  decide +kernel

theorem comb_mixed_pos : ∀ (i j : Fin 3) (m : Fin 8),
    i ≠ j → m &&& (combBit i ||| combBit j) = 0 → 0 < combMixed combTable i j m := by
  decide +kernel

/-- No choice of complemented bits makes all the mixed differences nonpositive. -/
theorem comb_frustration : ∀ flip : Fin 8, ∃ i j : Fin 3,
    i ≠ j ∧ 0 < combMixed (fun m => combTable (m ^^^ flip)) i j 0 := by
  decide +kernel

end JoinOrder.TreeClsHard

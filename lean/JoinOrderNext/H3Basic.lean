import JoinOrder.QueryGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Parameters and exact charges of the three-arm reduction

`J n` indexes switches by (item, arm); `key` flattens them in row-major
order. A true mask entry executes both pendant edges on the arm before its
delivery. The opposite choice defers the pair to the hub. Each switch has
multiplier `t` and total charge coefficient `c`; its two singleton steps
realize these independently. `price` is the undiscounted anchor cardinality.

The perturbation `d` centers the first-order cost at the off-arm Ising
energy. The oppositely growing row scales `L` and `K` force the three spins
of each row to have the orientation `lock`, up to a global sign per row.
On those orientations only the signed PARTITION square survives. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

abbrev Arm := Fin 3
abbrev J (n : ℕ) := Fin n × Arm
abbrev Mask (n : ℕ) := J n → Bool
abbrev Signs (n : ℕ) := Fin n → Bool

structure Input (n : ℕ) where
  w : Fin n → ℕ
  pos : ∀ i, 0 < w i
  nonempty : 0 < n

variable {n : ℕ}

def key (j : J n) : ℕ := 3 * j.1.val + j.2.val
def spin (b : Bool) : ℚ := if b then 1 else -1
def lock (s : Signs n) : Mask n := fun j => if j.2 = 1 then !s j.1 else s j.1
def mu (a : Arm) : ℚ := if a = 0 then 1/8 else if a = 1 then 1/4 else 1/2
def hubPay (a : Arm) : ℚ := if a = 0 then 8 else if a = 1 then 2 else 1
def hubTail (a : Arm) : ℚ := if a = 0 then 11 else if a = 1 then 3 else 1

namespace Input
variable (p : Input n)

def imbalance (s : Signs n) : ℚ := ∑ i, spin (s i) * (p.w i : ℚ)
def Yes : Prop := ∃ s, p.imbalance s = 0
def W : ℚ := ∑ i, (p.w i : ℚ)
def L (i : Fin n) : ℚ := 100 * p.W * 1024 ^ i.val
def K (i : Fin n) : ℚ := 100 * p.W * 1024 ^ (n - 1 - i.val)
def x (j : J n) : ℚ :=
  if j.2 = 0 then p.L j.1 + p.w j.1 else if j.2 = 1 then 2 * p.L j.1
  else 3 * p.L j.1 + (p.w j.1 : ℚ) / 7
def c (j : J n) : ℚ :=
  if j.2 = 0 then 9 * p.K j.1 / 2 - 4 * p.w j.1 else if j.2 = 1 then p.K j.1 - p.w j.1
  else p.K j.1 / 2

def energy (z : Mask n) : ℚ := ∑ j : J n, ∑ k : J n,
  if key j < key k ∧ j.2 ≠ k.2 then p.x j * p.c k * spin (z j) * spin (z k) else 0
def target : ℚ := ∑ i : Fin n,
  (-p.x (i, 0) * p.c (i, 1) - p.x (i, 1) * p.c (i, 2) + p.x (i, 0) * p.c (i, 2)
    - 2 * (p.w i : ℚ)^2 / 7)

def X : ℚ := ∑ j, p.x j
def C : ℚ := ∑ j, p.c j
def M : ℚ := 100 * (2 + (⌊p.X + p.C⌋₊ : ℚ))^4
def eps : ℚ := 1 / (10000 * p.M^4)
def B : ℚ := 1000 * p.M^4
def gamma (j : J n) : ℚ := p.x j / p.c j
def D (j : J n) : ℚ := p.M + ((n - 1 - j.1.val : ℕ) : ℚ) + hubTail j.2
def xAfter (j : J n) : ℚ := ∑ k : J n, if key j < key k then p.x k else 0
def cAfter (j : J n) : ℚ := ∑ k : J n, if key j < key k then p.c k else 0
def offC (j : J n) : ℚ := ∑ k : J n, if key j < key k ∧ j.2 ≠ k.2 then p.c k else 0
def offX (j : J n) : ℚ := ∑ k : J n, if key k < key j ∧ j.2 ≠ k.2 then p.x k else 0
def d (j : J n) : ℚ :=
  p.gamma j * (p.D j + p.cAfter j - p.offC j / 2) - p.xAfter j - p.offX j / 2
def price (j : J n) : ℚ := 1 + p.eps * p.d j
def t (j : J n) : ℚ := 1 - p.eps * p.x j

def Q : ℚ := ∑ j : J n, ∑ k : J n,
  if key j < key k ∧ j.2 ≠ k.2 then p.x j * p.c k else 0
def base : ℚ := 3 * (n : ℚ) + 3 * p.M + 11 + p.C
def first : ℚ := (∑ j, p.d j) - (∑ j, p.c j * p.xAfter j) - p.Q / 4
def center : ℚ := p.base + p.eps * (p.first + p.target / 4)
def cap : ℚ := p.center + p.eps / 28

def scale (s : Finset (J n)) : ℚ := ∏ j ∈ s, p.t j
def prior (z : Mask n) (j : J n) : Finset (J n) :=
  univ.filter fun k => k.2 = j.2 ∧ k.1 < j.1 ∧ z k = true
def onArm (z : Mask n) (a : Arm) : Finset (J n) :=
  univ.filter fun k => k.2 = a ∧ z k = true
def hubPrior (z : Mask n) (a : Arm) : Finset (J n) :=
  univ.filter fun k => k.2 ≤ a ∧ z k = true
def unpaidPrior (z : Mask n) (j : J n) : Finset (J n) :=
  univ.filter fun k => z k = true ∨ key j < key k

def anchorPay (z : Mask n) (j : J n) := p.price j * p.scale (prior z j)
def termPay (z : Mask n) (a : Arm) := p.M * p.scale (onArm z a)
def deliveryPay (z : Mask n) (a : Arm) := hubPay a * p.scale (hubPrior z a)
def optionPay (z : Mask n) (j : J n) :=
  if z j then p.c j * p.anchorPay z j else p.c j * p.scale (unpaidPrior z j)
def direct (z : Mask n) : ℚ :=
  (∑ j, p.anchorPay z j) + (∑ a, p.termPay z a) + (∑ a, p.deliveryPay z a)
    + ∑ j, p.optionPay z j

structure Bounds : Prop where
  m : 100 ≤ p.M
  x : ∀ j, 1 ≤ p.x j
  c : ∀ j, 50 ≤ p.c j
  total : 3 * (n : ℚ) + p.X + p.C + 11 ≤ p.M / 2
  small : p.X * (3 * (n : ℚ) + p.C) ≤ p.M
  eps : 0 < p.eps
  tiny : p.eps * p.X < 1 / 100
  d : ∀ j, 0 < p.d j ∧ p.d j ≤ 2 * p.X * p.M
  price : ∀ j, 1 < p.price j ∧ p.price j < 2
  rise : ∀ j k : J n, j.2 = k.2 → j.1 < k.1 → p.price j ≤ p.price k * (1 - p.eps * p.X)
  rank : ∀ j k, key j < key k → p.gamma j < p.gamma k
  t : ∀ j, 99 / 100 < p.t j ∧ p.t j < 1

end Input

end
end JoinOrder.H3

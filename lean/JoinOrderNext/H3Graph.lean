import JoinOrderNext.H3Basic

/-! # Three-arm inventory, low-price support shape and edge-indexed charges

`E.anchor j` links the preceding vertex (the seed if `j` is the first
anchor) to switch `j`. `E.term a` closes the trunk on arm `a`; `E.del a`
connects it to the common hub. The two pendant edges at a switch are `u`
and `v`. In any full plan an edge has one site: the first subtree covering
both ends. Internal sites form a laminar hierarchy indexed by all edges. -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

inductive V (n : ℕ) where
  | hub
  | seed (a : Arm)
  | anchor (j : J n)
  | term (a : Arm)
  | u (j : J n)
  | v (j : J n)
  deriving DecidableEq, Fintype

inductive E (n : ℕ) where
  | anchor (j : J n)
  | term (a : Arm)
  | del (a : Arm)
  | u (j : J n)
  | v (j : J n)
  deriving DecidableEq, Fintype

abbrev Support (n : ℕ) := Finset (V n)
abbrev Sites (n : ℕ) := E n → Support n

def last (a : Arm) : J n := (⟨n - 1, by have := NeZero.pos n; omega⟩, a)
def prev (j : J n) : V n := if j.1.val = 0 then .seed j.2
  else .anchor (⟨j.1.val - 1, by omega⟩, j.2)
def nextV (j : J n) : V n := if h : j.1.val + 1 < n then .anchor (⟨_, h⟩, j.2)
  else .term j.2

def E.left : E n → V n
  | .anchor j => prev j
  | .term a => .anchor (last a)
  | .del _ => .hub
  | .u j => .anchor j
  | .v j => .u j

def E.right : E n → V n
  | .anchor j => .anchor j
  | .term a => .term a
  | .del a => .term a
  | .u j => .u j
  | .v j => .v j

def Active (e : E n) (S : Support n) : Prop := e.left ∈ S ∧ e.right ∈ S

/-- The internal supports indexed by their crossing edges. -/
structure Layout (s : Sites n) : Prop where
  self : ∀ e, Active e (s e)
  down : ∀ e f, Active e (s f) → s e ⊆ s f
  sep : ∀ e f, Active e (s f) → Active f (s e) → e = f
  lam : ∀ e f, ¬Disjoint (s e) (s f) → Active e (s f) ∨ Active f (s e)

def Coherent (S : Support n) : Prop :=
  ∀ P : V n → Prop, (∀ e : E n, Active e S → (P e.left ↔ P e.right)) →
    ∀ x ∈ S, ∀ y ∈ S, P x → P y

def Attached (s : Sites n) (T : JoinTree (V n)) : Prop :=
  ∀ e, ∃ t, Subtree t T ∧ t.leafSet = s e

def Ordered (s : Sites n) : Prop :=
  ∀ a b : Arm, a < b → s (.del a) ⊂ s (.del b)

def Completed (S : Support n) : Finset (J n) := univ.filter fun k => V.v k ∈ S
def Delivered (S : Support n) : Finset Arm := univ.filter fun a => V.term a ∈ S
def Taken (s : Sites n) : Mask n := fun j => decide (V.hub ∉ s (.v j))

/-- For a low-price support, every touched path is a prefix from its seed. -/
structure Closed (S : Support n) : Prop where
  anchor : ∀ j, V.anchor j ∈ S → prev j ∈ S
  term : ∀ a, V.term a ∈ S → V.anchor (last a) ∈ S
  u : ∀ j, V.u j ∈ S → V.anchor j ∈ S
  v : ∀ j, V.v j ∈ S → V.u j ∈ S
  seed : ∀ a, V.seed a ∈ S → V.anchor (0, a) ∈ S

/-- A connected closed support is either one arm or delivered arms at the hub. -/
structure Shape (S : Support n) : Prop extends Closed S where
  full : V.hub ∈ S → ∀ a, V.seed a ∈ S → V.term a ∈ S
  one : V.hub ∉ S → ∀ a b, V.seed a ∈ S → V.seed b ∈ S → a = b

namespace Input
variable (p : Input n)

def factor : E n → ℚ
  | .anchor j => if j.1.val = 0 then p.price j / p.B^2
    else p.price j / p.price (⟨j.1.val - 1, by omega⟩, j.2) / p.B
  | .term a => p.M / p.price (last a) / p.B
  | .del a => mu a / p.M
  | .u j => (p.c j - p.t j) / p.B
  | .v j => p.t j / (p.c j - p.t j) / p.B

def vertexBase (v : V n) : ℚ := if v = .hub then 64 else p.B
def problem : Problem (V n) where
  Adj x y := ∃ e : E n, e.left = x ∧ e.right = y
  card S := (∏ v ∈ S, p.vertexBase v) * ∏ e : E n, if Active e S then p.factor e else 1

def partialPay (S : Support n) : ℚ :=
  ∏ j : J n, if V.u j ∈ S ∧ V.v j ∉ S then p.c j - p.t j else 1
def boundary (S : Support n) : ℚ :=
  (if V.hub ∈ S then 64 else 1) *
  (∏ j : J n, if V.anchor j ∈ S ∧ nextV j ∉ S then p.price j else 1) *
  ∏ a : Arm, if V.term a ∈ S then (if V.hub ∈ S then mu a else p.M) else 1

def bill (s : Sites n) : ℚ := ∑ e, p.problem.card (s e)

end Input

end
end JoinOrder.H3

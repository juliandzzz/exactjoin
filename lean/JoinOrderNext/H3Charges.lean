import JoinOrderNext.H3Graph

/-! # Local certificates used to compare canonical and unrestricted trees -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

namespace Input
variable (p : Input n)

def mass (S : Finset (J n)) : ℚ := ∑ j ∈ S, p.x j

def linear (z : Mask n) : ℚ :=
  (∑ j, (p.d j - p.mass (prior z j))) +
  (∑ a, -(p.M * p.mass (onArm z a))) +
  (∑ a, -(hubPay a * p.mass (hubPrior z a))) +
  ∑ j, if z j then p.c j * (p.d j - p.mass (prior z j))
       else -(p.c j * p.mass (unpaidPrior z j))

structure Products : Prop where
  lower : ∀ s, 1 - p.eps * p.X ≤ p.scale s
  upper : ∀ s, p.scale s ≤ 1
  anti : ∀ s t, s ⊆ t → p.scale t ≤ p.scale s
  error : ∀ s, 0 ≤ p.scale s - (1 - p.eps * p.mass s) ∧
    p.scale s - (1 - p.eps * p.mass s) ≤ (p.eps * p.X)^2

structure Prices : Prop where
  nonneg : ∀ S, 0 ≤ p.problem.card S
  closed : ∀ S, p.problem.card S < 4 * p.M → Closed S
  formula : ∀ S, Closed S →
    p.problem.card S = p.boundary S * p.scale (Completed S) * p.partialPay S

def hubCost (z : Mask n) (r : Arm → ℕ) (a : Arm) : ℚ :=
  (64 * ∏ b ∈ univ.filter (fun b => r b ≤ r a), mu b) *
  p.scale (univ.filter fun k => r k.2 ≤ r a ∧ z k = true)
def optCost (z : Mask n) (r : J n → ℕ) (j : J n) : ℚ :=
  if z j then p.c j * p.anchorPay z j
  else p.c j * p.scale (univ.filter fun k => z k = true ∨ r k < r j)

structure Ranked : Prop where
  deliveries : ∀ z r, Function.Injective r →
    (∑ a, p.deliveryPay z a) ≤ ∑ a, p.hubCost z r a
  deferred : ∀ z r, Set.InjOn r {j | z j = false} →
    (∑ j, p.optionPay z j) ≤ ∑ j, p.optCost z r j

structure Realized (s : Sites n) (T : JoinTree (V n)) : Prop where
  valid : IsValidPlan p.problem T
  sites : Attached s T
  cost : COut p.problem T = p.bill s
  count : (QueryGraph.cherries T).length = (univ.filter fun e => (s e).card = 2).card

end Input

end
end JoinOrder.H3

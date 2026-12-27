import JoinOrderNext.H2ProjectedReplay
import JoinOrderNext.H2Slope

/-! # Weighted squares from projected greedy traces

`Certificate` is local to each feasible right square. It identifies the four
oracle prices with the endpoint runs of a single plan, requires incremental
positivity on the visited offers, and requires that the greedy runs minimize
over the masks selected at other lower-bit settings. No affine support or slope
inequality is a hypothesis. The pre-cost may be added after projection.
-/

namespace JoinOrder.H2.Projected

open JoinOrder.H2.Positive
noncomputable section

namespace Plan

/-- The cross-setting optimality obligation concerns only actual frozen
scripts, not arbitrary decisions or comparisons between the two sides. -/
structure Sound (p : Plan) : Prop where
  checks : ∀ high x, p.Valid high x
  optimal : ∀ high x y,
    (p.finish high y).state.C ≤ (p.replay high x y).state.C

variable (p : Plan)

/-- Extend the oracle by zero off the interval, which is never queried. -/
def price (high : Bool) (θ : ℚ) : ℚ :=
  if h : 0 ≤ θ ∧ θ ≤ 1 then (p.finish high ⟨θ, h.1, h.2, p.low_growth⟩).state.C else 0

theorem price_at (high : Bool) (x : Setting p.j) :
    p.price high x.θ = (p.finish high x).state.C := by
  rw [price, dite_eq_left ⟨x.lo, x.hi⟩]

/-- Number of visited events on the two sides at one parameter, with the
lower residual counted on both sides, the high deferred event only on one. -/
theorem pair_length :
    (p.early.length + 1 + (p.tail false).length) +
      (p.early.length + 1 + (p.tail true).length) + 1 = 2 * p.events := by
  simp [events, tail]; omega

variable {p}

theorem Sound.support (h : p.Sound) (high : Bool) (x : Setting p.j)
    (y : ℚ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    p.price high y ≤ p.price high x.θ + (p.finish high x).slope * (y - x.θ) := by
  let r : Setting p.j := ⟨y, hy, hy1, p.low_growth⟩
  have le := (h.optimal high x r).trans_eq (p.replay_affine high x r).cost
  rw [p.price_at high x]
  exact (p.price_at high r).le.trans le

theorem Sound.ordered (h : p.Sound) : OrderedSlopes p.i.t (p.price false) (p.price true) := by
  intro x hx hx1
  let q : Setting p.j := ⟨x, hx, hx1, p.low_growth⟩
  exact ⟨(p.finish false q).slope, (p.finish true q).slope,
    p.normalized q (h.checks false q) (h.checks true q),
    h.support false q, h.support true q⟩

end Plan

/-- The two jobs and all four endpoint charges of a projected square. -/
structure Realizes (d : Chain.Data) (F : Chain.Mask → ℚ) (A : Chain.Mask) (i j : ℕ)
    (p : Plan) : Prop where
  high : p.i.t = d.t i
  low : p.j.t = d.t j
  sound : p.Sound
  empty : p.price false 0 = F A
  lowOnly : p.price false 1 = F (insert j A)
  highOnly : p.price true 0 = F (insert i A)
  both : p.price true 1 = F (insert i (insert j A))

def Certificate (d : Chain.Data) (F : Chain.Mask → ℚ) : Prop :=
  ∀ ⦃A : Chain.Mask⦄ ⦃i j : ℕ⦄, i < j → i ∉ A → j ∉ A →
    d.Ideal A → d.Ideal (insert i A) → d.Ideal (insert j A) → d.Ideal (insert i (insert j A)) →
    ∃ p : Plan, Realizes d F A i j p

variable {d : Chain.Data} {F : Chain.Mask → ℚ}

theorem squares (cert : Certificate d F) : d.Squares F := by
  apply slope_square_of_supports
  intro A i j hij ni nj ha hi hj hijA
  obtain ⟨p, h⟩ := cert hij ni nj ha hi hj hijA
  refine ⟨p.price false, p.price true, h.empty, h.lowOnly, h.highOnly, h.both, ?_⟩
  rw [← h.high]
  exact h.sound.ordered

theorem squares_add_form (cert : Certificate d F) (g : d.Form) :
    d.Squares (fun A => F A + g (d.vertex A)) := (squares cert).add_form g

/-- Exact LP equivalence for projection plus arbitrary affine pre-cost. -/
theorem lp_iff (cert : Certificate d F) (g : d.Form) (z : ℚ) :
    (∃ p, d.Epigraph (fun A => F A + g (d.vertex A)) p z) ↔
      ∃ A, d.Ideal A ∧ F A + g (d.vertex A) ≤ z :=
  Chain.Data.lp_iff (squares_add_form cert g)

end
end JoinOrder.H2.Projected

import JoinOrderNext.H2ProjectedTrace

/-! # Frozen-mask replay on a projected square

Selections are recorded by event position. Replaying a script never retests a
price comparison. Required predecessors are still present, since the sequence
of chosen sets is independent of the lower job setting. A fixed script is an
affine line in that setting; its coefficient is the final tangent slope.
-/

namespace JoinOrder.H2.Projected

open JoinOrder.H2.Positive
open scoped Classical
noncomputable section

inductive Action
  | defer (job : Job)
  | select (offer : Offer)

def Action.run : Action → Tangent → Tangent
  | .defer j => advance j
  | .select a => fun v => ⟨pre a v.state, a.t * v.slope⟩

def Action.enabled : Action → State → Prop
  | .defer _ => fun _ => True
  | .select a => fun z => a.need ⊆ z.chosen

def Event.freeze : Event → Tangent → Action
  | .pend j, _ => .defer j
  | .left a, v => if Take a v.state then .select a else .defer a.toJob

def record : List Event → Tangent → List Action
  | [], _ => []
  | e :: l, v => e.freeze v :: record l (e.run v)

def play : List Action → Tangent → Tangent
  | [], v => v
  | a :: l, v => play l (a.run v)

def Enabled : List Action → Tangent → Prop
  | [], _ => True
  | a :: l, v => a.enabled v.state ∧ Enabled l (a.run v)

variable {v w : Tangent} {j : Job} {x y : Setting j}

theorem Event.freeze_run (e : Event) (v : Tangent) : (e.freeze v).run v = e.run v := by
  cases e with
  | pend => rfl
  | left a =>
    by_cases h : Take a v.state <;> simp [freeze, run, Action.run, move, step, advance, h]

theorem record_length (l : List Event) (v : Tangent) : (record l v).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons _ _ ih => simp [record, ih]

theorem play_record (l : List Event) (v : Tangent) : play (record l v) v = scan l v := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp only [record, play, e.freeze_run, ih, scan]

theorem enabled_record (l : List Event) (eq : w.state.chosen = v.state.chosen) :
    Enabled (record l v) w := by
  induction l generalizing v w with
  | nil => trivial
  | cons e l ih =>
    rw [record, Enabled]
    constructor
    · cases e with
      | pend => trivial
      | left a =>
        simp only [Event.freeze]
        split
        · rename_i h; simpa only [Action.enabled, eq] using h.1
        · trivial
    · apply ih
      rw [← e.freeze_run v]
      cases e.freeze v <;> simp [Action.run, advance, pre, post, eq]

/-- Before the varied job, both mass and gate charge scale with its factor,
and the pre-only charge is independent of its setting. -/
private def Scaled (x y : Setting j) (v w : Tangent) : Prop :=
  ∃ T Q B : ℚ, v.state.T = T * x.factor ∧ w.state.T = T * y.factor ∧
    v.state.Q = Q * x.factor ∧ w.state.Q = Q * y.factor ∧
    v.state.C = B + Q * x.factor ∧ w.state.C = B + Q * y.factor ∧
    w.state.chosen = v.state.chosen

private theorem Scaled.run (h : Scaled x y v w) (a : Action) :
    Scaled x y (a.run v) (a.run w) := by
  obtain ⟨T, Q, B, vt, wt, vq, wq, vc, wc, sel⟩ := h
  cases a with
  | defer k =>
    refine ⟨k.t * T, Q + k.c * T, B, ?_, ?_, ?_, ?_, ?_, ?_, sel⟩ <;>
      simp only [Action.run, advance, post, vt, wt, vq, wq, vc, wc] <;> ring
  | select a =>
    refine ⟨a.t * T, a.t * Q, a.t * B + a.s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Action.run, pre, vt, wt, vq, wq, vc, wc, sel] <;> ring

private theorem Scaled.play (h : Scaled x y v w) (l : List Action) :
    Scaled x y (Projected.play l v) (Projected.play l w) := by
  induction l generalizing v w with
  | nil => exact h
  | cons a _ ih => exact ih (h.run a)

/-- After the varied job the terminal mass is constant and both charges
have the same slope. The selected set also agrees at every replayed prefix. -/
structure Affine (δ : ℚ) (v w : Tangent) : Prop where
  output : w.state.T = v.state.T
  cost : w.state.C = v.state.C + v.slope * δ
  gate : w.state.Q = v.state.Q + v.slope * δ
  chosen : w.state.chosen = v.state.chosen
  slope : w.slope = v.slope

private theorem Scaled.at_job (h : Scaled x y v w) :
    Affine (y.θ - x.θ) (residual x v.state) (residual y w.state) := by
  obtain ⟨T, Q, B, vt, wt, vq, wq, vc, wc, sel⟩ := h
  have px := x.pos.ne'
  have py := y.pos.ne'
  refine ⟨?_, ?_, ?_, sel, ?_⟩ <;>
    simp only [residual, margin, vt, wt, vq, wq, vc, wc] <;>
    field_simp <;> unfold Setting.factor <;> ring

variable {δ : ℚ}

theorem Affine.run (h : Affine δ v w) (a : Action) : Affine δ (a.run v) (a.run w) := by
  cases a with
  | defer k =>
    refine ⟨?_, ?_, ?_, h.chosen, h.slope⟩ <;>
      simp only [Action.run, advance, post, h.output, h.cost, h.gate] <;> ring
  | select a =>
    constructor <;> simp only [Action.run, pre, h.output, h.cost, h.gate, h.chosen, h.slope] <;> ring

theorem Affine.play (h : Affine δ v w) (l : List Action) :
    Affine δ (Projected.play l v) (Projected.play l w) := by
  induction l generalizing v w with
  | nil => exact h
  | cons a _ ih => exact ih (h.run a)

namespace Plan

variable (p : Plan) (high : Bool) (x y : Setting p.j)

def frozenEarly := record p.early (p.start high x)

def frozenTail := record (p.tail high) (p.enter high x)

/-- Replay the early choices at `x` using mass and residual for `y`. -/
def reenter : Tangent :=
  residual y (play (p.frozenEarly high x) (p.start high y)).state

def replay : Tangent := play (p.frozenTail high x) (p.reenter high x y)

theorem reenter_affine : Affine (y.θ - x.θ) (p.enter high x) (p.reenter high x y) := by
  have startEq : Scaled x y (p.start high x) (p.start high y) :=
    ⟨p.mass high, p.gateCost high, p.preBase, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h := (startEq.play (p.frozenEarly high x)).at_job
  simpa only [reenter, enter, frozenEarly, play_record] using h

theorem replay_enabled :
    Enabled (p.frozenEarly high x) (p.start high y) ∧
      Enabled (p.frozenTail high x) (p.reenter high x y) :=
  ⟨enabled_record _ rfl, enabled_record _ (p.reenter_affine high x y).chosen⟩

theorem replay_self : p.replay high x x = p.finish high x := by
  simp only [replay, frozenTail, reenter, frozenEarly, play_record, enter, finish]

/-- The selected predecessor requirements stay valid by `replay_enabled`.
This identity uses no positivity test or optimality assumption on replays. -/
theorem replay_affine : Affine (y.θ - x.θ) (p.finish high x) (p.replay high x y) := by
  have h := (p.reenter_affine high x y).play (p.frozenTail high x)
  simpa only [replay, frozenTail, play_record, finish] using h

/-- Includes both right jobs, whether or not the higher one is deferred. -/
def events : ℕ := p.early.length + 1 + p.middle.length + 1 + p.late.length

/-- One scan, and likewise one frozen replay, has linear length in the
explicit event data. The residual counts as one step. -/
theorem replay_length :
    (p.frozenEarly high x).length + 1 + (p.frozenTail high x).length =
      p.early.length + 1 + (p.tail high).length ∧
    p.early.length + 1 + (p.tail high).length ≤ p.events := by
  constructor
  · simp only [frozenEarly, frozenTail, record_length]
  · cases high <;> simp [events, tail] <;> omega

end Plan

end
end JoinOrder.H2.Projected

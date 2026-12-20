import JoinOrderNext.H2Positive

/-! # Coupled projection traces for one right-hand square

A trace merges the fixed pending jobs and the offers on the optimizing arm.
The lower right job is varied continuously; the higher is either deferred
or absorbed into the starting mass. Only actual greedy states are required
to pass the local incremental-charge test.
-/

namespace JoinOrder.H2.Projected

open JoinOrder.H2.Positive
open scoped Classical
noncomputable section

inductive Event
  | pend (job : Job)
  | left (offer : Offer)

def Event.job : Event → Job
  | .pend j => j
  | .left a => a.toJob

def Event.run : Event → Tangent → Tangent
  | .pend j => advance j
  | .left a => move a

def Event.valid : Event → State → Prop
  | .pend _ => fun _ => True
  | .left a => Proper a

def scan : List Event → Tangent → Tangent
  | [], v => v
  | e :: l, v => scan l (e.run v)

/-- Check each offer at the state at which it is actually visited. -/
def Checks : List Event → Tangent → Prop
  | [], _ => True
  | e :: l, v => e.valid v.state ∧ Checks l (e.run v)

def Rising (j : Job) : List Event → Prop
  | [] => True
  | e :: l => Before j e.job ∧ Rising e.job l

def lastJob (j : Job) : List Event → Job
  | [] => j
  | e :: l => lastJob e.job l

variable {v w : Tangent} {l : List Event} {i j : Job} {t : ℚ}

theorem scan_append (l r : List Event) (v : Tangent) :
    scan (l ++ r) v = scan r (scan l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => exact ih (e.run v)

theorem checks_append (l r : List Event) (v : Tangent) :
    Checks (l ++ r) v ↔ Checks l v ∧ Checks r (scan l v) := by
  induction l generalizing v with
  | nil => simp [Checks, scan]
  | cons e l ih => simp only [List.cons_append, Checks, ih, scan, and_assoc]

theorem scan_early (cmp : Compare t v.state w.state) (hv : Checks l v) (hw : Checks l w) :
    Compare t (scan l v).state (scan l w).state := by
  induction l generalizing v w with
  | nil => exact cmp
  | cons e l ih =>
    refine ih (v := e.run v) (w := e.run w) ?_ hv.2 hw.2
    cases e with
    | pend k => exact cmp.post k
    | left _ => exact cmp.step hv.1 hw.1

theorem scan_middle (mid : Middle i j v w) (order : Rising j l)
    (hv : Checks l v) (hw : Checks l w) :
    Middle i (lastJob j l) (scan l v) (scan l w) := by
  induction l generalizing j v w with
  | nil => exact mid
  | cons e l ih =>
    refine ih (j := e.job) (v := e.run v) (w := e.run w) ?_ order.2 hv.2 hw.2
    cases e with
    | pend _ => exact mid.advance order.1
    | left _ => exact mid.move order.1 hv.1 hw.1

theorem scan_late (late : Late t j v w) (order : Rising j l)
    (hv : Checks l v) (hw : Checks l w) :
    Late t (lastJob j l) (scan l v) (scan l w) := by
  induction l generalizing j v w with
  | nil => exact late
  | cons e l ih =>
    refine ih (j := e.job) (v := e.run v) (w := e.run w) ?_ order.2 hv.2 hw.2
    cases e with
    | pend _ => exact late.advance order.1
    | left _ => exact late.move order.1 hv.1 hw.1

/-- Sorted event data for a single square: `j` is the lower-ranked job and
`i` is the higher-ranked one. Both may have neutral multiplier. -/
structure Plan where
  i : Job
  j : Job
  high_growth : 1 ≤ i.t
  low_growth : 1 ≤ j.t
  m : ℚ
  positive : 0 < m
  q : ℚ
  nonneg : 0 ≤ q
  preBase : ℚ
  early : List Event
  middle : List Event
  late : List Event
  earlyOrder : early.Pairwise (fun a b => Before a.job b.job)
  upToLow : ∀ a ∈ early, Before a.job j
  betweenOrder : Rising j middle
  upToHigh : Before (lastJob j middle) i
  lateOrder : Rising i late

namespace Plan

variable (p : Plan)

def mass (high : Bool) : ℚ := if high then p.i.t * p.m else p.m

theorem mass_pos (high : Bool) : 0 < p.mass high := by
  cases high
  · exact p.positive
  · exact mul_pos p.i.pos p.positive

/-- Gate charge and output mass need not coincide: deferred negative
jobs have been absorbed into the gate. Both scale with the opposite arm. -/
def gateCost (high : Bool) : ℚ := if high then p.i.t * p.q else p.q

def start (high : Bool) (x : Setting p.j) : Tangent :=
  let u := p.mass high * x.factor
  let c := p.gateCost high * x.factor
  have hu : 0 < u := mul_pos (p.mass_pos high) x.pos
  have hc : 0 ≤ c := mul_nonneg (by
    cases high
    · exact p.nonneg
    · exact mul_nonneg p.i.pos.le p.nonneg) x.pos.le
  ⟨⟨u, p.preBase + c, c, ∅, hu, hc⟩, 0⟩

def enter (high : Bool) (x : Setting p.j) : Tangent :=
  residual x (scan p.early (p.start high x)).state

/-- The higher bit is already in the initial mass on the high side. -/
def tail (high : Bool) : List Event :=
  p.middle ++ (if high then p.late else Event.pend p.i :: p.late)

def finish (high : Bool) (x : Setting p.j) : Tangent :=
  scan (p.tail high) (p.enter high x)

def Valid (high : Bool) (x : Setting p.j) : Prop :=
  Checks p.early (p.start high x) ∧ Checks (p.tail high) (p.enter high x)

theorem start_compare (x : Setting p.j) :
    Compare p.i.t (p.start false x).state (p.start true x).state := by
  refine ⟨p.high_growth, ?_, ?_, ?_, Finset.Subset.rfl⟩
  · simp [start, mass, mul_assoc]
  · simp [start, gateCost, mul_assoc]
  · simp only [start, gateCost, Bool.false_eq_true, ite_false, ite_true]
    exact le_of_eq (by ring)

/-- The discrete phase comparisons give the normalized slope inequality on
the *actual* pair of traces, without requiring any statement about switches. -/
theorem normalized (x : Setting p.j) (lo : p.Valid false x) (hi : p.Valid true x) :
    (p.finish true x).slope ≤ p.i.t * (p.finish false x).slope := by
  have early := scan_early (p.start_compare x) lo.1 hi.1
  have mid : Middle p.i p.j (p.enter false x) (p.enter true x) := Middle.start x early
  obtain ⟨ml, ll⟩ := (checks_append _ _ _).mp lo.2
  obtain ⟨mh, lh⟩ := (checks_append _ _ _).mp hi.2
  have late := (scan_middle mid p.betweenOrder ml mh).cross p.upToHigh
  have endphase := scan_late late p.lateOrder ll.2 lh
  simpa only [finish, tail, Bool.false_eq_true, ite_false, ite_true, scan_append,
    scan, Event.run] using endphase.bend.slope

end Plan
end
end JoinOrder.H2.Projected

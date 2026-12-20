import JoinOrderNext.H2Stage
import JoinOrderNext.H2Offers

/-! # Flat two-arm schedules

`Divide` distinguishes free occurrences, even those with identical affine
coefficients. The two sides can be optimized independently after each
assignment, since the total multiplier of a tape is independent of order. -/

namespace JoinOrder.H2.Cutoff
noncomputable section
variable {A : Type*}

abbrev Tape (A : Type*) := List (Step A)

inductive Divide : Tape A → Tape A → List (Block A) → Prop
  | nil : Divide [] [] []
  | path {s p u} (a : Block A) : Divide s p u → Divide (.path a :: s) (.path a :: p) u
  | pre {s p u} (a : Block A) : Divide s p u → Divide (.free a :: s) (.free a :: p) u
  | post {s p u} (a : Block A) : Divide s p u → Divide (.free a :: s) p (a :: u)

def run (s : Tape A) := eval (norm s)

/-- Prices with the bridge factor already absorbed in both seed jobs. -/
def pairPrice (p q : Tape A) (u v : List (Block A)) (X : Envelope.Point) : ℚ :=
  X false * (run p).C + X true * (run q).C +
    X false * X true * (run p).T * (run q).T * (1 + (run ((u ++ v).map Step.free)).C)

def Flat (s t : Tape A) (X : Envelope.Point) (z : ℚ) : Prop :=
  ∃ p u q v, Divide s p u ∧ Divide t q v ∧ pairPrice p q u v X ≤ z

def unitPoint : Envelope.Point := fun _ => 1

def freeList (s : Tape A) : List (Block A) :=
  s.filterMap fun e => match e with | .path _ => none | .free a => some a

def FreeUnique (s : Tape A) : Prop := (freeList s).Nodup

/-- The outer part at a split. Nonnegative jobs alone are optional. -/
def Locked (s : Tape A) (p : Tape A) (u : List (Block A)) : Prop :=
  Divide s p u ∧ High 0 u

/-- A boundary is at an input gap. Positive jobs released inward of
that gap are postponed; only contracting jobs remain variable inside. -/
def innerTape (s : Tape A) : Tape A := s.filter (retain (fun b => decide (rank b < 0)))

def fixedPost (s : Tape A) : List (Block A) :=
  s.filterMap fun e => match e with
  | .path _ => none
  | .free a => if 0 ≤ rank a then some a else none

end
end JoinOrder.H2.Cutoff

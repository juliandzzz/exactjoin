import JoinOrderNext.H2Flat

/-! # Interfaces for rank-ordered scans of a projected arm -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset
noncomputable section
variable {A : Type*} (d : Arm A)

/-- Physical problem after incorporating the jobs indexed from `k` onwards. -/
def scanEval (k : ℕ) (g : Block A) (u : List (Block A)) : AffOp :=
  run (d.tape.filter (d.active (range d.n) k) ++ .path g :: u.map Step.free)

/-- Witness retained after declining an offer. -/
def declined (j : ℕ) (g : Block A) (u : List (Block A)) : Prop :=
  ∃ v, v <+: u ∧ High (rank (d.job j)) (u.drop v.length) ∧
    (d.scanEval j g v).C = (d.scanEval (j+1) g v).C + (d.job j).c * (d.scanEval (j+1) g v).T

/-- A trace counts down the remaining releases and records the actual pending blocks. -/
inductive Flow : ℕ → ℕ → List Event → List (Block A) → Prop
  | nil (k : ℕ) : Flow k k [] []
  | pend {k l e u} (a : Block A) : Flow k l e u → Flow k l (.pend a.toJob :: e) (a :: u)
  | left {k l e u} (h : k < d.n) : Flow k l e u → Flow (k+1) l (.left (d.offer k h) :: e) u

def Sorted (e : List Event) : Prop := e.Pairwise (fun a b => Before a.job b.job)

end
end JoinOrder.H2.Cutoff.Arm

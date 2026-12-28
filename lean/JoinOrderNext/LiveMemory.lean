import JoinOrderNext.LiveMemory.Antitone
import JoinOrderNext.LiveMemory.Z34

/-!
Peak live memory and memory-capped root-inclusive work on the source join model.

* `LiveMem` minimizes peak over the two depth-first child orders.
* `AntitoneOnConnected.exists_caterpillar_le` preserves both objectives at once.
* `LiveStar.run_exists` and `LiveStar.Run.exact` give a total two-direction
  algorithm, correct for every tie choice. `LiveStar.Z34.frontier` exhibits
  two incomparable outcomes even under strict contraction.
-/

namespace JoinOrder.LiveStar

open Spine AlgebraComplete

/-- A successful run returns a feasible plan minimizing work over *all*
feasible plans; failure rules out any feasible plan. -/
theorem Run.exact {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R} {d : Factors p}
    {c : R} {H : ℚ} {out : Option (List R)} (hg : Run d c H out) (hs : IsStar p c)
    (h : Positive d) :
    match out with
    | none => ¬ ∃ t, IsValidPlan p t ∧ LiveMem p t ≤ H
    | some xs => IsValidPlan p (plan c xs) ∧ LiveMem p (plan c xs) ≤ H ∧
        ∀ t, IsValidPlan p t → LiveMem p t ≤ H → COut p (plan c xs) ≤ COut p t := by
  cases out with
  | none => exact (hg.failure_iff hs h).mp rfl
  | some xs => exact (hg.optimal hs h).2

end JoinOrder.LiveStar

import JoinOrderNext.StartupDual.Growth
import JoinOrderNext.StartupDual.Peel
import JoinOrderNext.StartupDual.Priority
import JoinOrderNext.StartupDual.Witness

/-! # Lower certificates for mixed-drift tree search

* `agendaKey_mono`, `startup_settled`, `startup_exit_inclusive` and
  `startup_exit_proper` certify the two size gates at a complete agenda boundary.
* `growthBound_le` charges first growth below a two-cherry junction.
* `anchored_peel_envelope` handles arbitrary singleton-peel horizons.
* `Z29.root_overlap` and `Witness.first_disjoint_fails` rule out adding the root
  at the inclusive gate and terminating a pair-dependent scan prematurely.

These certify mathematical prices, not an implementation of a heap or a DP. -/

namespace JoinOrder.StartupDual

open QueryGraph AlgebraComplete

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}

/-- Independent prices combine by maximum, not by addition. -/
theorem two_cherry_bound (d : Factors p) (c : Charts p) (hg : (queryGraph p).IsAcyclic)
    (hz : d.floor = 0) {S : Finset V} {t : JoinTree V} (ht : On p S t) (hk : hSat t = 2)
    {D : ℕ} (hh : D + 4 ≤ S.card) :
    max (↑(growthBound p S) : WithTop ℚ) (peelEnvelope d c S 2 D) ≤ ↑(COut p t) := by
  refine max_le (WithTop.coe_mono (growthBound_le hg ht ?_))
    (anchored_peel_envelope d c hg hz ht hk hh)
  unfold hSat at hk
  omega

end JoinOrder.StartupDual

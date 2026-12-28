import JoinOrderNext.Wave14.Limit
import JoinOrderNext.Wave14.GroupBy
import JoinOrderNext.Wave14.Parallel
import JoinOrderNext.Wave14.ParallelWitness
import JoinOrderNext.Wave14.Unit

/-!
# Wave 14: demand, partial aggregation and two-worker schedules

* `Limit`: oriented demand, terminal repricing, symmetric reduction, Z75 and sharp regret.
* `GroupBy`: weighted finite-bag semantics and the marked-plan optima in Z76.
* `Parallel`: a service-curve proof of the two-worker preemptive recurrence.
* `ParallelWitness`: independent lane schedules and lower bounds for Z77.
* `Unit`: real-time nonpreemptive path schedules under a live-output cap.

These modules verify the structural claims and witnesses, not the surrounding
hardness reductions, asymptotic ratio bounds, or physical database behavior.
-/

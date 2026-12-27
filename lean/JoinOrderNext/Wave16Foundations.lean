import JoinOrderNext.Wave16.ReducedApprox
import JoinOrderNext.Wave16.WanderMixture
import JoinOrderNext.Wave16.NonEqui

/-!
# Wave 16: reduced trees, join walks, and order-statistic predicates

* `ReducedApprox`: strict factor four for recursive minimax on nonempty trees,
  and the exact left-deep factor `⌊n/2⌋`. `TwoColor` supplies the fully reduced
  finite path family (Z79), using the row-ID semantics of Wave 13.
* `WanderMixture`: unconditional second moments, convexity and the best-root
  guarantee, the transposed twins (Z80) and the missing middle root (Z82).
* `NonEqui`: the uniform directed-path cutoff and Z78, and adjacent exchanges
  in mixed-orientation stars under the order-statistic cardinality law.

These results concern output cost and sampling moments, not running time,
hardness of approximation or optimality of the minimax approximation factor.
-/

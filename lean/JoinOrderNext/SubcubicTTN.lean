import JoinOrderNext.SubcubicTTN.Network
import JoinOrderNext.SubcubicTTN.Size
import JoinOrderNext.SubcubicTTN.T5
import JoinOrderNext.SubcubicTTN.Tight

/-!
Closed uniform subcubic tensor trees with a branch, no spill or overwrite.

The tree model is intrinsic: cut at any bond, orient each side toward that
bond, and use `Ctx` to specify a join at any depth. `Same` moves the marked
bond across a vertex. `TTN.Network.Tree.liveMem` identifies the same port
bills on the labelled join model.

* `Plan.extension` bounds a fragment with arbitrarily many virtual children.
* `Closed.Achieves.lower` is the lower bound for each connected plan.
  `Closed.envelope` and `tripod_optimum` establish sharpness for every rank.
* `Closed.exact_small` and `Closed.exact_below_190` give the exact regime;
  `T5_refutation` is the first counterexample.
* `Closed.ratio` bounds every instance. `sharp_ratio` gives the supremum
  for fixed dimension; `global_ratio` takes all dimensions together.
-/

namespace JoinOrder.SubcubicTTN

theorem global_ratio :
    IsLUB {x : ℚ | ∃ (d : ℕ) (hd : 2 ≤ d) (G : Closed), x = (G.best d : ℚ) / G.optimum hd}
      (3/2) := by
  constructor
  · rintro x ⟨d, hd, G, rfl⟩
    exact (G.ratio hd).1.trans (G.ratio hd).2
  · intro q hq
    have h : (1 : ℚ) + 1/(2 : ℕ) ≤ q := by
      apply (sharp_ratio (d := 2) le_rfl).2
      rintro x ⟨G, rfl⟩; exact hq ⟨2, le_rfl, G, rfl⟩
    norm_num at h ⊢
    exact h

end JoinOrder.SubcubicTTN

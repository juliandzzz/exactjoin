import JoinOrderNext.TreeClsHardEdges
import JoinOrderNext.TreeClsHardCombLift
import JoinOrderNext.TreeClsHardNine

/-!
# Hardness on exact two-edge-leg trees and finite comb obstructions

`spider_signed_reduction` and `subcubic_signed_reduction` give the unary, signed
unit gap. The exponential lift below reuses the same legal joins and additive
target. `spider_rank_one` and `subcubic_rank_one` have *polynomial bit lengths*,
not polynomial magnitudes. `RelativeDecision` includes both the usual relative
approximation specification in normalized units and the physical cost thresholds.
The two smooth results are exact decision reductions only. The underlying
bounded-number 3-Partition hardness and P versus NP are external, as in Theorem 3.2.

The two finite certificates are `CombLift.global_pointwise` (with the strict mixed
differences `comb_mixed_pos`), and `Nine.non_transfer` / `Nine.mt_four_minimum`.
-/

namespace JoinOrder.TreeClsHard

open Finset StrongHardnessComplete QueryGraph
open scoped Classical
noncomputable section

variable {n s : ℕ} (m : NMTSInstance n) (f : Leg n → Fin s) (g M : ℚ)

/-- Quantitative certificate for the exact decision reduction. -/
structure ExponentialReduction (Y : Prop) (N : ℕ) : Prop where
  tree : (queryGraph (lifted m f g M)).IsTree
  size : Fintype.card (V s (Leg n)) ≤ N
  floorFree : LiftEncoding m f g M N
  cap_encoding : Small (2 ^ bitBudget N) (liftCap m s g M)
  rank : valuationRank (pendantMultipliers m f g M) = 1
  decision : Y ↔ ∃ t, IsValidPlan (lifted m f g M) t ∧ COut (lifted m f g M) t < liftCap m s g M

variable (u : ThreePartitionInstance) (layout : Leg u.n → Fin s)

theorem exponential_reduction (hs : 0 < s) (hu : s ≤ u.n ^ 2)
    (r : Ratio (height (toNMTS u) s)) :
    let a := toNMTS u
    ExponentialReduction a layout r.value (amplitude a r) u.Has3Partition (unaryBound u.k u.B) := by
  intro a
  refine ⟨graph_tree layout _ rfl hs, (a.unary_bounds hs hu).vertices, encode_ratio a layout hs hu r,
    cap_bits a r hs hu, pendant_rank a layout _ _ r.large (amplitude_pos a r), ?_⟩
  exact (flow_iff u).trans (lifted_decision a layout _ _ hs r.large r.close (amplitude_pos a r))

/-- Relative approximation in the consecutive-ratio instance is enough to decide
the source instance. Its inverse precision is bounded by the original unary polynomial. -/
structure RankOneReduction : Prop where
  exactReduction : let a := toNMTS u
    ExponentialReduction a layout (generator a s) (multiplier a s) u.Has3Partition (unaryBound u.k u.B)
  approximation : let a := toNMTS u
    RelativeDecision (rankProblem a layout) (rankUnit a s) u.Has3Partition (a.offset s)
      (unaryBound u.k u.B)

theorem rank_one_reduction (hs : 0 < s) (hu : s ≤ u.n ^ 2) : RankOneReduction u layout := by
  let a := toNMTS u
  have h₂ : 2 ≤ height a s := by have := mass_height a hs; omega
  let r := Ratio.consecutive (height a s) h₂
  have he : r.value = generator a s := by
    change (((height a s + 1 : ℕ) : ℚ) / height a s) = _
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self (height_positive a hs).ne']
    rfl
  constructor
  · have h := exponential_reduction u layout hs hu r
    dsimp only at h
    rw [he] at h
    exact h
  · apply relative_of_gap _ _ (rank_unit_pos a hs) _ (a.unary_bounds hs hu).accuracy
    rw [flow_iff]
    exact rank_gap a layout hs

/-- Every lifted instance on the one-port layout has exactly the spider graph. -/
def liftedSpiderIso (g M : ℚ) :
    queryGraph (lifted (toNMTS u) (fun _ => (0 : Fin 1)) g M) ≃g TreeClsGraph.spider2 (u.n ^ 2) :=
  spiderIso u

/-- Relabelling the indexed legs by `portIndex` fixes the entire spine. -/
def liftedSubcubicIso (g M : ℚ) :
    queryGraph (lifted (toNMTS u) (portIndex u.n) g M) ≃g TreeClsGraph.doubleComb (u.n ^ 2) :=
  subcubicIso u

/-- In both exact layouts every pendant multiplier has the forward exponent,
not merely some exponent in the same cyclic subgroup. -/
theorem exact_pendant_formula (g M : ℚ) (hg : 0 < g) (hM : 0 < M) :
    let a := toNMTS u
    let forward := fun {s : ℕ} (f : Leg u.n → Fin s) =>
      ∀ x y, (queryGraph (lifted a f g M)).neighborSet y = {x} →
        attachment a f g M x y = g ^ a.steps s y
    forward (fun _ => (0 : Fin 1)) ∧ forward (portIndex u.n) := by
  have h := (toNMTS u).hn
  let i : Fin u.n := ⟨0, by omega⟩
  have hs : Function.Surjective (fun _ : Leg u.n => (0 : Fin 1)) :=
    fun _ => ⟨(i, i), Subsingleton.elim _ _⟩
  exact ⟨fun _ _ => pendant_forward _ _ _ _ hs hg hM,
    fun _ _ => pendant_forward _ _ _ _ (portIndex u.n).surjective hg hM⟩

theorem spider_rank_one : RankOneReduction u (fun _ => (0 : Fin 1)) := by
  have := (toNMTS u).hn
  exact rank_one_reduction u _ (by decide) (by nlinarith)

theorem subcubic_rank_one : RankOneReduction u (portIndex u.n) := by
  have := (toNMTS u).hn
  exact rank_one_reduction u _ (by positivity) le_rfl

/-- A fixed-prime restriction on **all primitives**, not just the pendant multipliers. -/
def SmoothReduction : Prop :=
  let a := toNMTS u
  ∃ r : Ratio (height a s), r.smooth ∧ SmoothPrimitives a layout r.value (amplitude a r) ∧
    ExponentialReduction a layout r.value (amplitude a r) u.Has3Partition (unaryBound u.k u.B)

theorem smooth_reduction (hs : 0 < s) (hu : s ≤ u.n ^ 2) : SmoothReduction u layout := by
  have h := mass_height (toNMTS u) hs
  obtain ⟨r, hr⟩ := Ratio.exists_smooth (height (toNMTS u) s) (by omega)
  exact ⟨r, hr, smooth_edges _ _ r hr, exponential_reduction u layout hs hu r⟩

theorem spider_smooth : SmoothReduction u (fun _ => (0 : Fin 1)) := by
  have := (toNMTS u).hn
  exact smooth_reduction u _ (by decide) (by nlinarith)

theorem subcubic_smooth : SmoothReduction u (portIndex u.n) := by
  have := (toNMTS u).hn
  exact smooth_reduction u _ (by positivity) le_rfl

end
end JoinOrder.TreeClsHard

import JoinOrderNext.CostSmallPlans
import JoinOrderNext.CostSufficiency
import JoinOrder.Spine

/-!
# Homogeneous local charges on floor-free spines

The branch plans are fixed. Their internal costs add a permutation-invariant term;
only the charges along the spine participate in adjacent sequence interchange.
-/

namespace JoinOrder.CostEquivalence

open Spine QueryGraph
noncomputable section

def homogeneousCost (G : ℚ → ℚ) : LocalCost :=
  fun x y z => ↑(x * y * G (z / (x * y)))

theorem homogeneousCost_symmetric (G : ℚ → ℚ) : SymmetricCost (homogeneousCost G) := by
  intro x y z
  simp only [homogeneousCost, mul_comm x y]

variable {R : Type*} [Fintype R] [DecidableEq R] {p : Problem R}

/-- A fixed side plan and the selectivity of its connecting edge. -/
structure EdgeStep (p : Problem R) where
  branch : JoinTree R
  f : ℚ
  branch_pos : 0 < p.card branch.leafSet
  edge_pos : 0 < f

def EdgeStep.payload (s : EdgeStep p) : JoinTree R × ℚ :=
  (s.branch, p.card s.branch.leafSet * s.f)

/-- The factor certificate can be supplied one bridge ratio at a time. -/
theorem EdgeStep.spineFactors_cons_iff (s : EdgeStep p) {S : Finset R} (hS : 0 < p.card S)
    (xs : List (EdgeStep p)) :
    SpineFactors p S ((s :: xs).map EdgeStep.payload) ↔
      p.card (S ∪ s.branch.leafSet) / (p.card S * p.card s.branch.leafSet) = s.f ∧
        SpineFactors p (S ∪ s.branch.leafSet) (xs.map EdgeStep.payload) := by
  simp only [List.map_cons, EdgeStep.payload, SpineFactors,
    div_eq_iff (mul_pos hS s.branch_pos).ne', mul_comm s.f, mul_assoc]

/-- A certified tree split supplies exactly the factor required by `SpineFactors`. -/
theorem EdgeStep.spineFactors_of_bridge {cap : Bool} {q : FactorizedProblem cap R}
    (s : EdgeStep q.problem) {S e : Finset R} (hd : Disjoint S s.branch.leafSet)
    (hb : Bridge q.E S s.branch.leafSet e) (hf : s.f = q.f e)
    {xs : List (EdgeStep q.problem)}
    (ht : SpineFactors q.problem (S ∪ s.branch.leafSet) (xs.map EdgeStep.payload)) :
    SpineFactors q.problem S ((s :: xs).map EdgeStep.payload) :=
  (s.spineFactors_cons_iff (q.card_pos _) xs).mpr ⟨(q.bridge_ratio hd hb).trans hf.symm, ht⟩

variable (G : ℚ → ℚ) (hG : ∀ f, 0 < f → 0 ≤ G f)

/-- For branch size `b` and selectivity `f`, the multiplier is `b*f`, the slope `b*G f`. -/
def EdgeStep.op (s : EdgeStep p) : AffOp :=
  ⟨s.payload.2, p.card s.branch.leafSet * G s.f,
    (mul_pos s.branch_pos s.edge_pos).le, mul_nonneg s.branch_pos.le (hG _ s.edge_pos)⟩

theorem EdgeStep.op_T (s : EdgeStep p) : (s.op G hG).T = p.card s.branch.leafSet * s.f := rfl

theorem EdgeStep.op_C (s : EdgeStep p) : (s.op G hG).C = p.card s.branch.leafSet * G s.f := rfl

theorem EdgeStep.charge (s : EdgeStep p) {x : ℚ} (hx : 0 < x) :
    homogeneousCost G x (p.card s.branch.leafSet) (x * s.payload.2) =
      ↑(x * (s.op G hG).C) := by
  simp only [homogeneousCost, EdgeStep.op, EdgeStep.payload, ← mul_assoc,
    mul_div_cancel_left₀ s.f (mul_pos hx s.branch_pos).ne']

def edgeBlock (xs : List (EdgeStep p)) : AffOp := (xs.map (EdgeStep.op G hG)).prod

theorem edgeBlock_append (xs ys : List (EdgeStep p)) :
    edgeBlock G hG (xs ++ ys) = edgeBlock G hG xs * edgeBlock G hG ys := by
  simp only [edgeBlock, List.map_append, List.prod_append]

theorem edgeBlock_T_pos (xs : List (EdgeStep p)) : 0 < (edgeBlock G hG xs).T := by
  induction xs with
  | nil => exact zero_lt_one
  | cons s xs ih => exact mul_pos (mul_pos s.branch_pos s.edge_pos) ih

theorem edgeBlock_C_pos (hpos : ∀ f, 0 < f → 0 < G f) {xs : List (EdgeStep p)} (hne : xs ≠ []) :
    0 < (edgeBlock G hG xs).C := by
  obtain _ | ⟨s, xs⟩ := xs
  · exact (hne rfl).elim
  exact add_pos_of_pos_of_nonneg (mul_pos s.branch_pos (hpos _ s.edge_pos))
    (mul_nonneg (s.op G hG).hT (edgeBlock G hG xs).hC)

/-- `SpineFactors` states the floor-free output law at every actual join. -/
theorem homogeneousCost_appendSpine {t : JoinTree R} {xs : List (EdgeStep p)}
    (ht : 0 < p.card t.leafSet) (hf : SpineFactors p t.leafSet (xs.map EdgeStep.payload)) :
    let t' := t.appendSpine (xs.map EdgeStep.branch)
    p.card t'.leafSet = p.card t.leafSet * (edgeBlock G hG xs).T ∧
      planCost (homogeneousCost G) p t' = planCost (homogeneousCost G) p t +
        (xs.map fun s => planCost (homogeneousCost G) p s.branch).sum +
        ↑(p.card t.leafSet * (edgeBlock G hG xs).C) := by
  induction xs generalizing t with
  | nil => simp [edgeBlock]
  | cons s xs ih =>
    have hstep : p.card (t.leafSet ∪ s.branch.leafSet) = p.card t.leafSet * s.payload.2 := hf.1
    have hpos : 0 < p.card (t.join s.branch).leafSet := by
      rw [JoinTree.leafSet_join, hstep]
      exact mul_pos ht (mul_pos s.branch_pos s.edge_pos)
    obtain ⟨hcard, hcost⟩ := ih hpos (by rw [JoinTree.leafSet_join]; exact hf.2)
    have hprod : edgeBlock G hG (s :: xs) = s.op G hG * edgeBlock G hG xs := rfl
    simp only [List.map_cons, JoinTree.appendSpine_cons, hcard, hcost, JoinTree.leafSet_join,
      planCost, hstep, s.charge G hG ht, List.sum_cons, hprod, AffOp.mul_T, AffOp.mul_C,
      show (s.op G hG).T = s.payload.2 from rfl, Rat.cast_mul, Rat.cast_add]
    constructor <;> ring

/-- The suffix sees the same multiplier, so even its slope drops out of the comparison. -/
theorem affOp_swap_iff {x : ℚ} (hx : 0 < x) (pre u v post : AffOp) (hp : 0 < pre.T) :
    x * (pre * u * v * post).C ≤ x * (pre * v * u * post).C ↔
      (u.T - 1) * v.C ≤ (v.T - 1) * u.C := by
  rw [mul_le_mul_iff_right₀ hx, mul_assoc pre u v, mul_assoc pre v u]
  simp only [AffOp.mul_C, AffOp.mul_T, mul_comm u.T v.T, add_le_add_iff_right,
    add_le_add_iff_left, mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

/-- F. Division-free ASI works even at zero charge. The comparison depends
neither on the initial cardinality nor on the blocks before or after the swap. -/
theorem homogeneousCost_asi {t : JoinTree R} (ht : 0 < p.card t.leafSet)
    (pre u v post : List (EdgeStep p))
    (huv : SpineFactors p t.leafSet ((pre ++ u ++ v ++ post).map EdgeStep.payload))
    (hvu : SpineFactors p t.leafSet ((pre ++ v ++ u ++ post).map EdgeStep.payload)) :
    planCost (homogeneousCost G) p (t.appendSpine ((pre ++ u ++ v ++ post).map EdgeStep.branch)) ≤
      planCost (homogeneousCost G) p (t.appendSpine ((pre ++ v ++ u ++ post).map EdgeStep.branch)) ↔
    ((edgeBlock G hG u).T - 1) * (edgeBlock G hG v).C ≤
      ((edgeBlock G hG v).T - 1) * (edgeBlock G hG u).C := by
  rw [(homogeneousCost_appendSpine G hG ht huv).2, (homogeneousCost_appendSpine G hG ht hvu).2]
  simp only [edgeBlock_append, List.map_append, List.sum_append]
  rw [add_right_comm _ (List.sum (u.map fun s => planCost (homogeneousCost G) p s.branch))
    (List.sum (v.map fun s => planCost (homogeneousCost G) p s.branch)),
    add_le_add_iff_left, Rat.cast_le]
  exact affOp_swap_iff ht _ _ _ _ (edgeBlock_T_pos G hG pre)

/-- With positive charges, nonempty blocks have a scalar rank. -/
theorem homogeneousCost_asi_rank (hpos : ∀ f, 0 < f → 0 < G f)
    {t : JoinTree R} (ht : 0 < p.card t.leafSet)
    (pre u v post : List (EdgeStep p)) (hu : u ≠ []) (hv : v ≠ [])
    (huv : SpineFactors p t.leafSet ((pre ++ u ++ v ++ post).map EdgeStep.payload))
    (hvu : SpineFactors p t.leafSet ((pre ++ v ++ u ++ post).map EdgeStep.payload)) :
    let op := edgeBlock (p := p) G (fun f hf => (hpos f hf).le)
    planCost (homogeneousCost G) p (t.appendSpine ((pre ++ u ++ v ++ post).map EdgeStep.branch)) ≤
      planCost (homogeneousCost G) p (t.appendSpine ((pre ++ v ++ u ++ post).map EdgeStep.branch)) ↔
    ((op u).T - 1) / (op u).C ≤ ((op v).T - 1) / (op v).C := by
  dsimp only
  have hnn := fun f hf => (hpos f hf).le
  rw [div_le_div_iff₀ (edgeBlock_C_pos G hnn hpos hu) (edgeBlock_C_pos G hnn hpos hv)]
  exact homogeneousCost_asi G hnn ht pre u v post huv hvu

/-- A slope change at selectivity `1/2`, independent of the current input. -/
def kinkG (f : ℚ) : ℚ := max f (f / 2 + 1 / 4)

theorem kinkG_ge (f : ℚ) : f ≤ kinkG f := le_max_left _ _

theorem kinkG_pos (f : ℚ) (hf : 0 < f) : 0 < kinkG f := hf.trans_le (kinkG_ge f)

theorem homogeneousCost_kinkG {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (z : ℚ) :
    homogeneousCost kinkG x y z = ↑(max z (z / 2 + x * y / 4)) := by
  have hxy := mul_pos hx hy
  rw [homogeneousCost, kinkG, mul_max_of_nonneg _ _ hxy.le]
  have hz : x * y * (z / (x * y)) = z := by field_simp
  rw [hz, mul_add, ← mul_div_assoc, hz, ← mul_div_assoc, mul_one]

/-- Bases `(3,1,18)` on `0–1–2` with edge factors `2/3` and `1/6`. -/
def kinkPath (cap : Bool) : FactorizedProblem cap (Fin 3) where
  E := path₃
  b i := if i = 0 then 3 else if i = 1 then 1 else 18
  f e := if 0 ∈ e then 2 / 3 else 1 / 6
  size := by decide
  base := by intro i; split_ifs <;> norm_num
  factor := by intro e _; split <;> norm_num [Factor]

private theorem kinkPath_cards (cap : Bool) :
    let p := (kinkPath cap).problem
    p.card {0} = 3 ∧ p.card {1} = 1 ∧ p.card {2} = 18 ∧
      p.card {0, 1} = 2 ∧ p.card {1, 2} = 3 ∧ p.card {0, 1, 2} = 6 := by
  have h01 : edgesIn path₃ {0, 1} = {{0, 1}} := by decide
  have h12 : edgesIn path₃ {1, 2} = {{1, 2}} := by decide
  have h012 : edgesIn path₃ {0, 1, 2} = path₃ := by decide
  simp only [FactorizedProblem.problem, kinkPath, edgesIn_singleton (E := path₃) (by decide),
    h01, h12, h012]
  norm_num [path₃, show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide]

private theorem kinkPath_cost (cap : Bool) (c : LocalCost) :
    planCost c (kinkPath cap).problem left₃ = c 2 18 6 + c 3 1 2 ∧
    planCost c (kinkPath cap).problem right₃ = c 3 3 6 + c 1 18 3 := by
  obtain ⟨h0, h1, h2, h01, h12, h012⟩ := kinkPath_cards cap
  simp only [left₃, right₃, planCost, JoinTree.leafSet_join, JoinTree.leafSet_leaf,
    Finset.singleton_union, Finset.insert_union, h0, h1, h2, h01, h12, h012, add_zero, and_self]

private theorem kinkPath_lower (cap : Bool) : Lower (kinkPath cap).problem Finset.univ 8 := by
  obtain ⟨_, _, _, h01, h12, h012⟩ := kinkPath_cards cap
  have hroot : (kinkPath cap).problem.card Finset.univ = 6 := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    exact h012
  have h : 8 = (kinkPath cap).problem.card Finset.univ + 2 := by rw [hroot]; norm_num
  rw [h]
  apply SmallPlans.lower_three (by decide)
  intro e he
  change e ∈ path₃ at he
  simp only [path₃, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact h01.ge
  · rw [h12]; norm_num

theorem kinkPath_witness (cap : Bool) :
    let p := (kinkPath cap).problem
    let c := homogeneousCost kinkG
    IsOptimalPlan p left₃ ∧ IsValidPlan p right₃ ∧
      COut p left₃ = 8 ∧ COut p right₃ = 9 ∧
      planCost c p left₃ = 14 ∧ planCost c p right₃ = 12 := by
  have hv : IsValidPlan (kinkPath cap).problem left₃ ∧
      IsValidPlan (kinkPath cap).problem right₃ := by
    simp only [left₃, right₃, IsValidPlan, IsFullPlan, NoCrossProducts,
      HasCrossingEdge, CrossAdj, FactorizedProblem.problem, kinkPath]
    decide
  obtain ⟨_, _, _, h01, h12, h012⟩ := kinkPath_cards cap
  have houts : COut (kinkPath cap).problem left₃ = 8 ∧
      COut (kinkPath cap).problem right₃ = 9 := by
    simp only [left₃, right₃, COut_join, COut_leaf, JoinTree.leafSet_join,
      JoinTree.leafSet_leaf, Finset.singleton_union, Finset.insert_union, h01, h12, h012]
    norm_num
  obtain ⟨hl, hr⟩ := houts
  refine ⟨⟨hv.1, fun t ht => hl.trans_le (kinkPath_lower cap t (on_univ_iff_valid.mpr ht))⟩,
    hv.2, hl, hr, ?_⟩
  obtain ⟨h₁, h₂⟩ := kinkPath_cost cap (homogeneousCost kinkG)
  rw [h₁, h₂]
  norm_num [homogeneousCost, kinkG, max_def]

theorem kinkPath_not_tests (cap : Bool) : ¬ Tests cap (homogeneousCost kinkG) path₃ := by
  intro h
  obtain ⟨hl, hr, _, _, h₁, h₂⟩ := kinkPath_witness cap
  have hle := ((h (kinkPath cap) rfl left₃).mpr hl).2 right₃ hr
  rw [h₁, h₂] at hle
  norm_num at hle

/-- Adding node and edge potentials cannot give this reversal. -/
theorem kink_not_gauge (cap : Bool) : ¬ TreeForm cap (homogeneousCost kinkG) := by
  intro h
  apply kinkPath_not_tests cap
  intro q hq
  apply (h.ranking q (q.inventory ?_)).sameOpt
  rw [hq]
  decide

end
end JoinOrder.CostEquivalence

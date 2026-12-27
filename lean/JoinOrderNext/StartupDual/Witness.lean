import JoinOrderNext.CostBasic

/-!
# The five-vertex path where first-disjoint growth overprices two cherries

Edge sets are supports. All bases are one; the four factors are `1/2, 1/2, 1, 1/4`.
The full support realizes every edge minimum, so the first-growth scan can
use a single common price for every crossing. Costs include the root.
-/

namespace JoinOrder.StartupDual.Witness

open CostEquivalence QueryGraph

/-- The factorized five-vertex path, with unit bases. -/
def path : Capped 5 where
  E := {{0, 1}, {1, 2}, {2, 3}, {3, 4}}
  b _ := 1
  f e := if 1 ∈ e then 1 / 2 else if 4 ∈ e then 1 / 4 else 1
  size := by decide
  base := by intro; exact one_pos
  factor := by intro e _; split_ifs <;> norm_num [Factor]

local notation "V" => Fin 5
local notation "Support" => Finset V

local instance : DecidableRel path.problem.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ({x, y} : Support) ∈ path.E))

theorem graph_eq : queryGraph path.problem = SimpleGraph.pathGraph 5 := by
  ext x y
  rw [SimpleGraph.pathGraph_adj]
  change x ≠ y ∧ (path.problem.Adj x y ∨ path.problem.Adj y x) ↔ _
  revert x y
  decide +kernel

theorem isTree : (queryGraph path.problem).IsTree := by
  rw [graph_eq]
  exact SimpleGraph.isTree_pathGraph.mpr (by decide)

/-- An adjacent two-cherry pair followed by a singleton peel. -/
def plan : JoinTree V :=
  .join (.leaf 0) (.join (.join (.leaf 1) (.leaf 2)) (.join (.leaf 3) (.leaf 4)))

theorem plan_facts : IsValidPlan path.problem plan ∧ (cherries plan).length = 2 ∧
    COut path.problem plan = 15 / 16 := by
  simp only [IsValidPlan, IsFullPlan, plan, NoCrossProducts, HasCrossingEdge, CrossAdj]
  decide +kernel

/-- Common price of every edge, attained on the full support. -/
def price : ℚ := path.problem.card Finset.univ

theorem price_eq : price = 1 / 16 := by decide +kernel

private theorem proper_floor : ∀ S : Support, S ≠ Finset.univ → 1 / 8 ≤ path.problem.card S := by
  decide +kernel

theorem price_min (e : Support) : IsLeast {x | ∃ S : Support, e ⊆ S ∧
    ((queryGraph path.problem).induce (↑S : Set V)).Connected ∧ path.problem.card S = x} price := by
  have h := plan_facts.1
  have hc := connected_support h.1.1 h.2
  rw [h.1.2] at hc
  refine ⟨⟨Finset.univ, Finset.subset_univ _, hc, rfl⟩, ?_⟩
  rintro _ ⟨S, _, _, rfl⟩
  by_cases hu : S = Finset.univ
  · rw [hu]; exact le_refl _
  rw [price_eq]
  exact (show (1 : ℚ) / 16 ≤ 1 / 8 by norm_num).trans (proper_floor S hu)

/-! ## The sorted scan, with or without the inner-loop break -/

def delta (e : Support) : ℚ := path.problem.card e - price

/-- Ties use the numeric bit mask of the edge. -/
def mask (e : Support) : ℕ := ∑ v ∈ e, 2 ^ v.val

def order : List Support := [{3, 4}, {0, 1}, {1, 2}, {2, 3}]

theorem order_edges : order.toFinset = queryEdges path.problem := by
  rw [show order.toFinset = path.E by decide]
  ext e
  rw [mem_queryEdges]
  constructor
  · intro he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (path.size _ he)
    exact ⟨x, y, hxy, Or.inl ⟨hxy, he⟩, rfl⟩
  · rintro ⟨x, y, _, h, rfl⟩
    exact path.crossing_mem h

theorem order_sorted : order.Pairwise (fun a b =>
    delta a < delta b ∨ (delta a = delta b ∧ mask a < mask b)) := by
  decide +kernel

/-- Only later edges qualify as partners. The shortcut takes just the first disjoint one
in each suffix, not the best one after the growth correction. -/
def pairs (firstOnly : Bool) : List Support → List (Support × Support)
  | [] => []
  | a :: es =>
    let ds := es.filter fun b => decide (Disjoint a b)
    ((if firstOnly then ds.take 1 else ds).map fun b => (a, b)) ++ pairs firstOnly es

/-- All eligible first extensions of `a`, excluding either cherry's vertices. The
crossed edge has price `price` by `price_min`, regardless of its endpoints. -/
def moves (a b : Support) : List ℚ :=
  ((List.finRange 5).filter fun v =>
    decide (v ∉ a ∪ b ∧ ∃ u ∈ a, path.problem.Adj u v)).map fun v =>
      path.problem.card (insert v a) - price

def growth (a b : Support) : Option ℚ :=
  if ∃ u ∈ a, ∃ v ∈ b, path.problem.Adj u v then some 0
  else (moves a b ++ moves b a).min?

/-- Sum of edge minima plus root, less the maximum edge minimum (all equal). -/
def base : ℚ := order.length * price + path.problem.card Finset.univ - price

/-- Compare the two partner rules without any other pruning. Missing growth for a
nonadjacent pair fails the scan rather than silently dropping it. -/
def scan (firstOnly : Bool) : Option ℚ := do
  let values ← (pairs firstOnly order).mapM fun (a, b) => do
    let g ← growth a b
    return base + delta a + delta b + g
  values.min?

theorem scan_details :
    order.map delta = [3 / 16, 7 / 16, 7 / 16, 15 / 16] ∧
    pairs true order = [({3, 4}, {0, 1}), ({0, 1}, {2, 3})] ∧
    pairs false order = [({3, 4}, {0, 1}), ({3, 4}, {1, 2}), ({0, 1}, {2, 3})] ∧
    growth {3, 4} {0, 1} = some (3 / 16) ∧ growth {3, 4} {1, 2} = some 0 := by
  decide +kernel

theorem scan_values : scan true = some (17 / 16) ∧ scan false = some (7 / 8) := by
  decide +kernel

/-! ## Exact optimum for two cherries

Deduct `1/8` from each proper charge and `1/16` from the root. This leaves nonnegative
charges, and every two disjoint cherries still cost at least `1/2` in total. Restoring
the three proper deductions and the root gives `1/2 + 3/8 + 1/16 = 15/16`.
-/

private def refund (S : Support) : ℚ := if S = Finset.univ then 1 / 16 else 0

private def residual : Problem V where
  Adj := path.problem.Adj
  card S := path.problem.card S - 1 / 8 + refund S

private theorem reprice {S : Support} {t : JoinTree V} (ht : On path.problem S t) :
    On residual S t ∧ COut path.problem t + 1 / 8 + refund S = COut residual t + S.card / 8 := by
  induction t generalizing S with
  | leaf v =>
    refine ⟨⟨ht.1, ht.2.1, trivial⟩, ?_⟩
    have h : ∀ v : V, refund {v} = 0 := by decide +kernel
    rw [← ht.1, JoinTree.leafSet_leaf, h]
    simp
  | join l r ihl ihr =>
    obtain ⟨hl, hr, cut⟩ := joinChildren ht
    obtain ⟨hl', el⟩ := ihl hl
    obtain ⟨hr', er⟩ := ihr hr
    refine ⟨⟨ht.1, ht.2.1, ht.2.2.1, hl'.2.2, hr'.2.2⟩, ?_⟩
    obtain ⟨hc, hcl, hcr⟩ := legalCard cut
    have noRefund (X : Support) (hX : X.card < S.card) : refund X = 0 := by
      have h := Finset.card_le_card (Finset.subset_univ S)
      exact ite_eq_right (fun e => by rw [e] at hX; omega)
    rw [noRefund _ (by omega)] at el er
    rw [COut_join, COut_join, cut.1, hc, Nat.cast_add]
    have e : residual.card S = path.problem.card S - 1 / 8 + refund S := rfl
    linarith

private theorem residual_matching (M : List Support) (hm : M.length = 2)
    (hd : M.Pairwise Disjoint) (he : ∀ e ∈ M, EdgeWithin residual Finset.univ e) :
    1 / 2 ≤ (M.map residual.card).sum := by
  have edges (e) (h : e ∈ M) : e ∈ path.E := by
    obtain ⟨x, _, y, _, _, hxy, rfl⟩ := he e h
    exact path.crossing_mem hxy
  have pairs_bound : ∀ a ∈ path.E, ∀ b ∈ path.E, Disjoint a b →
      1 / 2 ≤ residual.card a + residual.card b := by decide +kernel
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hm
  simpa using pairs_bound a (edges _ (by simp)) b (edges _ (by simp))
    ((List.pairwise_cons.mp hd).1 b (by simp))

/-- Every valid plan with at least two cherries pays the claimed optimum. -/
theorem lower {t : JoinTree V} (ht : IsValidPlan path.problem t) (hk : 2 ≤ (cherries t).length) :
    15 / 16 ≤ COut path.problem t := by
  obtain ⟨hr, he⟩ := reprice (on_univ_iff_valid.mpr ht)
  have nonneg : ∀ S, 0 ≤ residual.card S := by decide +kernel
  have h := matching_lower_of_cherryCount nonneg (by decide) residual_matching hr hk
  norm_num [refund] at he
  linarith [nonneg Finset.univ]

/-- The first-disjoint scan exceeds the attained two-cherry optimum, whereas scanning
all disjoint partners gives `7/8`. This is a failure even as a lower bound. -/
theorem first_disjoint_fails :
    scan true = some (17 / 16) ∧ scan false = some (7 / 8) ∧
    IsLeast {x | ∃ t, IsValidPlan path.problem t ∧ (cherries t).length = 2 ∧
      COut path.problem t = x} (15 / 16) ∧
    ¬ RestrictedLower path.problem Finset.univ (fun t => (cherries t).length = 2) (17 / 16) := by
  obtain ⟨hv, hk, hc⟩ := plan_facts
  refine ⟨scan_values.1, scan_values.2, ⟨⟨plan, hv, hk, hc⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, h, rfl⟩
    exact lower ht h.ge
  · intro h
    have bad := h plan (on_univ_iff_valid.mpr hv) hk
    linarith

end JoinOrder.StartupDual.Witness

import JoinOrderNext.TreeApprox.Greedy

/-! # Pendant normalization for multiplicative join costs

Only nonsingleton connected supports are charged by `COut`. At a leaf `u`,
multiply its base by the incoming multiplier and divide each incident edge
by the same amount. This works even on an isolated edge: apply the change
at both endpoints. At a nonleaf, a three-vertex test forces expansion.
-/

namespace JoinOrder.TreeApprox

open AlgebraComplete QueryGraph Finset TreeCuts
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {u v : V}

/-- Monotonicity on charged supports, with no constraint on singleton keys. -/
def NonsingletonMonotone (p : Problem V) : Prop :=
  ∀ ⦃S T : Finset V⦄, Connected p S → Connected p T → 2 ≤ S.card → S ⊆ T →
    p.card S ≤ p.card T

private noncomputable def leafScale (d : Factors p) (u : V) : Rat :=
  if h : ∃ v, LeafAt p univ u v then d.q h.choose u else 1

private theorem connectedOne (p : Problem V) (x : V) : Connected p {x} :=
  connectedOn ⟨.leaf x, rfl, by simp, trivial⟩

private theorem extendConnected {S : Finset V} (hc : Connected p S) (hu : u ∈ S)
    (ha : (queryGraph p).Adj u v) : Connected p (insert v S) := by
  rw [← union_singleton]
  unfold Connected
  rw [coe_union]
  exact SimpleGraph.connected_induce_union hc.preconnected (connectedOne p v).preconnected
    hu (by simp) ha

variable (d : Factors p) (hb : ∀ x, 0 < d.base x) (he : ∀ e ∈ queryEdges p, 0 < d.edge e)

include hb he in
private theorem leafScale_pos (x : V) : 0 < leafScale d x := by
  unfold leafScale
  split
  next h =>
    have ha := h.choose_spec.adj.symm
    exact mul_pos (hb _) (he _ (mem_queryEdges.mpr ⟨_, _, ha.ne, ha.2, rfl⟩))
  · exact one_pos

include hb he in
private theorem leafScale_le_q (hf : d.floor = 0) (hg : (queryGraph p).IsAcyclic)
    (hm : NonsingletonMonotone p) (ha : (queryGraph p).Adj u v) :
    leafScale d u ≤ d.q v u := by
  unfold leafScale
  split
  next h => rw [h.choose_spec.unique v (mem_univ _) ha]
  next h =>
    obtain ⟨z, hz, hne⟩ : ∃ z, (queryGraph p).Adj u z ∧ z ≠ v := by
      by_contra! hno
      exact h ⟨v, mem_univ _, mem_univ _, ha, fun x _ => hno x⟩
    have hc : Connected p {u, z} := extendConnected (connectedOne p z) (by simp) hz.symm
    have hu : u ∈ ({u, z} : Finset V) := by simp
    have hv : v ∉ ({u, z} : Finset V) := by simp [ha.ne.symm, hne.symm]
    have hl : LeafAt p {v, u, z} v u := by
      refine ⟨by simp, by simp, ha.symm, ?_⟩
      intro x hx hxv
      have hx' := (mem_insert.mp hx).resolve_left hxv.ne.symm
      exact (connected_crossing_unique hg hc (connectedOne p v)
        (disjoint_coe.mpr (disjoint_singleton_right.mpr hv)) hu (by simp) ha hx' (by simp)
        hxv.symm).1
    have hpos : 0 < d.raw {u, z} := mul_pos (prod_pos fun x _ => hb x)
      (prod_pos fun e h => he e (mem_filter.mp h).1)
    have hle := hm hc (extendConnected hc hu ha) (by simp [hz.ne]) (subset_insert _ _)
    rw [d.card_eq, d.card_eq, hf, max_eq_right (d.raw_nn _), max_eq_right (d.raw_nn _),
      hl.raw d, erase_insert hv] at hle
    exact (mul_le_mul_iff_right₀ hpos).mp (by rwa [mul_one])

private theorem neighborIn {S : Finset V} (hc : Connected p S) (hs : 2 ≤ S.card) (hu : u ∈ S) :
    ∃ v ∈ S, (queryGraph p).Adj u v := by
  let : Nontrivial (S : Set V) := Set.nontrivial_coe_sort.mpr
    (nontrivial_coe.mpr (one_lt_card_iff_nontrivial.mp hs))
  obtain ⟨v, hv⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
  exact ⟨v, v.property, hv⟩

/-- Each nontrivial scale occurs exactly once among the internal edge endpoints. -/
private theorem leafScale_product {S : Finset V} (hc : Connected p S) (hs : 2 ≤ S.card) :
    (∏ e ∈ edgesIn (queryEdges p) S, ∏ x ∈ e, leafScale d x) = ∏ x ∈ S, leafScale d x := by
  calc
    _ = ∏ e ∈ edgesIn (queryEdges p) S, ∏ x ∈ S, if x ∈ e then leafScale d x else 1 := by
      refine prod_congr rfl fun e he => ?_
      rw [prod_ite_mem, inter_eq_right.mpr (mem_filter.mp he).2]
    _ = _ := by
      rw [prod_comm]
      refine prod_congr rfl fun x hx => ?_
      by_cases hl : ∃ y, LeafAt p univ x y
      · obtain ⟨y, hy, ha⟩ := neighborIn hc hs hx
        have hyS : hl.choose ∈ S := hl.choose_spec.unique y (mem_univ _) ha ▸ hy
        have h := hl.choose_spec.restrict hx hyS (subset_univ S)
        rw [h.edges, prod_insert (by simp [edgesIn, insert_subset_iff]), ite_eq_left (by simp)]
        have no : ∀ e ∈ edgesIn (queryEdges p) (S.erase x), x ∉ e := by
          intro e he hx'
          exact notMem_erase _ _ ((mem_filter.mp he).2 hx')
        rw [prod_eq_one (fun e he => ite_eq_right (no e he)), mul_one]
      · simp [leafScale, hl]

private theorem sameCost {p' : Problem V}
    (hcard : ∀ S, Connected p S → 2 ≤ S.card → p'.card S = p.card S)
    {S : Finset V} {t : JoinTree V} (ht : On p S t) : COut p' t = COut p t := by
  induction t generalizing S with
  | leaf => rfl
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    obtain ⟨hs, hL, hR⟩ := legalCard hc
    have hconn := connectedOn ⟨_, ht⟩
    rw [COut_join, COut_join, hc.1, hcard _ hconn (by omega), ihl hl, ihr hr]

include hb he in
/-- Pendant normalization preserves adjacency and every legal plan cost, while
making both orientations of every edge expanding. Acyclicity suffices; no
minimum vertex count is needed. -/
theorem exists_expanding_gauge (hf : d.floor = 0) (hg : (queryGraph p).IsAcyclic)
    (hm : NonsingletonMonotone p) :
    ∃ (p' : Problem V) (d' : Factors p'), p'.Adj = p.Adj ∧ Expanding d' ∧
      ∀ t, IsValidPlan p t → COut p' t = COut p t := by
  let b (x : V) := d.base x * leafScale d x
  let f (e : Finset V) := d.edge e / ∏ x ∈ e, leafScale d x
  have hpos := leafScale_pos d hb he
  have hb' (x : V) : 0 < b x := mul_pos (hb x) (hpos x)
  have he' (e) (h : e ∈ queryEdges p) : 0 < f e :=
    div_pos (he e h) (prod_pos fun x _ => hpos x)
  let p' : Problem V := ⟨p.Adj, fun S => max 0 ((∏ x ∈ S, b x) *
    ∏ e ∈ edgesIn (queryEdges p) S, f e)⟩
  let d' : Factors p' := ⟨b, f, 0, fun x => (hb' x).le, fun e h => (he' e h).le,
    le_rfl, fun _ => rfl⟩
  refine ⟨p', d', rfl, ⟨hg, rfl, hb', he', ?_⟩, ?_⟩
  · intro u v ha
    change 1 ≤ b v * f {v, u}
    dsimp only [b, f]
    rw [prod_pair ha.ne.symm, ← mul_div_assoc, mul_right_comm (d.base v),
      mul_comm (leafScale d v) (leafScale d u), mul_div_mul_right _ _ (hpos v).ne']
    exact (one_le_div₀ (hpos u)).mpr (leafScale_le_q d hb he hf hg hm ha)
  · intro t ht
    refine sameCost (p' := p') ?_ (on_univ_iff_valid.mpr ht)
    intro S hc hs
    dsimp only [p', b, f]
    rw [d.formula, hf, prod_mul_distrib, prod_div_distrib, leafScale_product d hc hs,
      ← mul_div_assoc, mul_right_comm _ (∏ x ∈ S, leafScale d x),
      mul_div_cancel_right₀ _ (prod_pos fun x _ => hpos x).ne']

/-! ## A three-vertex path where raw minimax balancing exceeds 4/3 -/

namespace PendantExample

/-- The factor on `12` is `3 / b`. Take `b = 6` before normalization and `b = 3`
afterwards. Only the uncharged singleton key at vertex `2` changes on the path. -/
def path (b : Rat) : Problem (Fin 3) where
  Adj := (SimpleGraph.pathGraph 3).Adj
  card S := if 2 ∈ S then if 1 ∈ S then 3 else b else 1

private theorem graph_eq (b : Rat) : queryGraph (path b) = SimpleGraph.pathGraph 3 := by
  ext i j
  refine ⟨fun h => ?_, fun h => ⟨h.ne, Or.inl h⟩⟩
  exact h.2.elim id fun e => (show (SimpleGraph.pathGraph 3).Adj j i from e).symm

def factors (b : Rat) (hb : 0 < b) : Factors (path b) where
  base x := if x = 2 then b else 1
  edge e := if e = {1, 2} then 3 / b else 1
  floor := 0
  base_nn _ := by split <;> positivity
  edge_nn _ _ := by split; exact div_nonneg (by norm_num) hb.le; exact zero_le_one
  floor_nn := le_rfl
  formula S := by
    have he : ({1, 2} : Finset (Fin 3)) ∈ queryEdges (path b) :=
      mem_queryEdges.mpr ⟨1, 2, by decide, Or.inl (SimpleGraph.pathGraph_adj.mpr (by decide)), rfl⟩
    rw [prod_ite_eq' S 2 (fun _ => b), prod_ite_eq' _ {1, 2} (fun _ => 3 / b)]
    simp only [edgesIn, mem_filter, he, true_and, insert_subset_iff, singleton_subset_iff]
    by_cases h₂ : (2 : Fin 3) ∈ S
    · by_cases h₁ : (1 : Fin 3) ∈ S
      · norm_num [path, h₁, h₂, mul_div_cancel₀ _ hb.ne']
      · simp [path, h₁, h₂, hb.le]
    · simp [path, h₂]

private theorem charged {S : Finset (Fin 3)} (hc : Connected (path 6) S) (hs : 2 ≤ S.card)
    (b : Rat) : (path b).card S = if 2 ∈ S then 3 else 1 := by
  by_cases h₂ : (2 : Fin 3) ∈ S
  · obtain ⟨y, hy, ha⟩ := neighborIn hc hs h₂
    rw [graph_eq, SimpleGraph.pathGraph_adj] at ha
    have h₁ : (1 : Fin 3) ∈ S := (show y = 1 by omega) ▸ hy
    simp [path, h₁, h₂]
  · simp [path, h₂]

private theorem mono : NonsingletonMonotone (path 6) := by
  intro S T hc ht hs hst
  rw [charged hc hs, charged ht (hs.trans (card_le_card hst))]
  by_cases h₂ : (2 : Fin 3) ∈ S
  · simp [h₂, hst h₂]
  · simp [h₂]; split <;> norm_num

def rawPlan : JoinTree (Fin 3) := .join (.leaf 0) (.join (.leaf 1) (.leaf 2))
def optPlan : JoinTree (Fin 3) := .join (.join (.leaf 0) (.leaf 1)) (.leaf 2)

/-- Check the finite minimax comparisons even against disconnected bipartitions. -/
private theorem combine {b : Rat} {A B : Finset (Fin 3)} {l r : JoinTree (Fin 3)}
    (hl : Greedy (path b) A l) (hr : Greedy (path b) B r)
    (hc : HasCrossingEdge (path b) A B)
    (check : Disjoint A B ∧ key (path b) A ≤ key (path b) B ∧
      ∀ X Y, X ∪ Y = A ∪ B → Disjoint X Y → X.Nonempty → Y.Nonempty →
        key (path b) B ≤ max (key (path b) X) (key (path b) Y)) :
    Greedy (path b) (A ∪ B) (.join l r) := by
  obtain ⟨i, hi, j, hj, hij⟩ := hc
  refine .join (u := i) (v := j) ⟨⟨_, hl.on⟩, ⟨_, hr.on⟩, check.1, hi, hj, hij⟩
    ⟨check.2.1, ?_⟩ hl hr
  rintro X Y ⟨he, hd, ⟨x, hx, y, hy, _⟩, _⟩
  exact check.2.2 X Y he hd ⟨_, hx⟩ ⟨_, hy⟩

private theorem rawGreedy : Greedy (path 6) univ rawPlan := by
  rw [show (univ : Finset (Fin 3)) = {0} ∪ ({1} ∪ {2}) by decide]
  exact combine (.leaf 0) (combine (.leaf 1) (.leaf 2)
    ⟨1, by decide, 2, by decide, .inl (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    (by decide +kernel))
    ⟨0, by decide, 1, by decide, .inl (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    (by decide +kernel)

private theorem normalizedGreedy : Greedy (path 3) univ optPlan := by
  rw [show (univ : Finset (Fin 3)) = ({0} ∪ {1}) ∪ {2} by decide]
  exact combine (combine (.leaf 0) (.leaf 1)
    ⟨0, by decide, 1, by decide, .inl (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    (by decide +kernel)) (.leaf 2)
    ⟨1, by decide, 2, by decide, .inl (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    (by decide +kernel)

private theorem tree (b : Rat) : (queryGraph (path b)).IsTree := by
  rw [graph_eq, SimpleGraph.isTree_pathGraph]
  decide

private theorem optimal : IsOptimalPlan (path 6) optPlan := by
  refine ⟨(on_univ_iff_valid (p := path 3)).mp normalizedGreedy.on, fun t ht => ?_⟩
  have hl := cherryLower (p := path 6) (S := univ) (b := 1) (by decide)
    (factors 6 (by decide)).card_nn (by
      intro i _ j _ _
      dsimp [path]
      split_ifs <;> norm_num) t (on_univ_iff_valid.mpr ht)
  exact le_trans (by norm_num [optPlan, path]) hl

/-- The raw minimax split `0 | 12` costs 6 against optimum 4. Normalization
preserves every legal cost and makes the optimal split `01 | 2` minimax. -/
theorem z22 :
    (queryGraph (path 6)).IsTree ∧ NonsingletonMonotone (path 6) ∧
    (factors 6 (by decide)).floor = 0 ∧
    (∀ x, 0 < (factors 6 (by decide)).base x) ∧
    (∀ e ∈ queryEdges (path 6), 0 < (factors 6 (by decide)).edge e) ∧
    (factors 6 (by decide)).q 1 2 < 1 ∧
    Greedy (path 6) univ rawPlan ∧ IsValidPlan (path 6) rawPlan ∧
    COut (path 6) rawPlan = 6 ∧ COut (path 6) optPlan = 4 ∧ IsOptimalPlan (path 6) optPlan ∧
    (4 / 3) * COut (path 6) optPlan < COut (path 6) rawPlan ∧
    Expanding (factors 3 (by decide)) ∧ Greedy (path 3) univ optPlan ∧
    ∀ t, IsValidPlan (path 6) t → COut (path 3) t = COut (path 6) t := by
  have hraw : COut (path 6) rawPlan = 6 := by norm_num [rawPlan, path]
  have hopt : COut (path 6) optPlan = 4 := by norm_num [optPlan, path]
  refine ⟨tree _, mono, rfl, ?_, ?_, ?_, rawGreedy, on_univ_iff_valid.mp rawGreedy.on,
    hraw, hopt, optimal, by norm_num [hraw, hopt], ?_, normalizedGreedy, ?_⟩
  · intro x; dsimp [factors]; split <;> norm_num
  · intro e _; dsimp [factors]; split <;> norm_num
  · norm_num [Factors.q, factors]
  · refine ⟨(tree 3).isAcyclic, rfl, ?_, ?_, ?_⟩
    · intro x; dsimp [factors]; split <;> norm_num
    · intro e _; norm_num [factors]
    · intro i j _; norm_num [Factors.q, factors]; split <;> norm_num
  · intro t ht
    refine sameCost (p' := path 3) ?_ (on_univ_iff_valid.mpr ht)
    intro S hc hs
    rw [charged hc hs, charged hc hs]

end PendantExample

end JoinOrder.TreeApprox

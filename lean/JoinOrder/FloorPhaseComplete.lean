import JoinOrder.FloorPhase
import JoinOrder.QueryGraph
import Mathlib.Combinatorics.SimpleGraph.Diam

open Finset SimpleGraph
namespace JoinOrder.FloorPhaseComplete
open FloorPhase QueryGraph JoinTree

/-! The unit-floor reduction, on the full binary join-tree domain. Each edge is
indexed by its child. `none` is the seed branch, not an ordinary arm. -/

abbrev Branch (k : ℕ) := Option (Fin (3 * k) ⊕ Fin (k - 1))

inductive SpiderVert (k : ℕ) where
  | hub
  | top (r : Branch k)
  | tip (r : Branch k)
  deriving DecidableEq

open SpiderVert
variable {k : ℕ}

def vertices (k : ℕ) : Option (Branch k ⊕ Branch k) ≃ SpiderVert k where
  toFun
    | none => hub
    | some (.inl r) => top r
    | some (.inr r) => tip r
  invFun
    | hub => none
    | top r => some (.inl r)
    | tip r => some (.inr r)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance : Fintype (SpiderVert k) := Fintype.ofEquiv _ (vertices k)
instance : Inhabited (SpiderVert k) := ⟨hub⟩

def parent : SpiderVert k → SpiderVert k
  | hub => hub
  | top _ => hub
  | tip r => top r

variable (P : Instance)

def seed : Finset (SpiderVert k) := {hub, top none}

/-- Directed multiplier, including the unscaled base at the hub. -/
def q : SpiderVert P.k → ℚ
  | hub => P.M
  | top none => 1 / (2 * P.M)
  | tip none => 1
  | top (some r) => P.a r
  | tip (some r) => P.t r / P.a r

def selectivity (v : SpiderVert P.k) : ℚ := q P v / P.M

def raw (S : Finset (SpiderVert P.k)) : ℚ :=
  ∏ v ∈ S, if parent v ∈ S then q P v else P.M

def floorSpiderProblem : Problem (SpiderVert P.k) where
  Adj x y := y ≠ hub ∧ parent y = x
  card S := max 1 (raw P S)

instance : DecidableRel (floorSpiderProblem P).Adj := fun x y =>
  inferInstanceAs (Decidable (y ≠ hub ∧ parent y = x))

theorem M_gt_two : 2 < P.M := by
  obtain ⟨h, _, h₁, h₂⟩ := P.threshold_bounds
  linarith [P.nonseed_pairs.1]

private theorem mpos : 0 < P.M := by linarith [M_gt_two P]

theorem selectivity_bounds (v : SpiderVert P.k) :
    0 < selectivity P v ∧ selectivity P v ≤ 1 := by
  have hm := mpos P
  obtain ⟨hs, hd, ha⟩ := P.selectivity_bounds
  match v with
  | hub => simp [selectivity, q, hm.ne']
  | top none => simpa only [selectivity, q, div_div, pow_two, mul_assoc] using hs
  | tip none => exact hd
  | top (some r) => exact (ha r).1
  | tip (some r) => simpa [selectivity, q, div_div] using (ha r).2

theorem factorization (S : Finset (SpiderVert P.k)) :
    (floorSpiderProblem P).card S = max 1
      ((∏ _v ∈ S, P.M) * ∏ v ∈ S.filter (fun v => v ≠ hub ∧ parent v ∈ S), selectivity P v) := by
  change max 1 (raw P S) = _
  rw [prod_filter, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro v hv
  by_cases hh : v = hub
  · subst v; simp [parent, hv, q]
  simp [hh, selectivity, mul_ite, mul_div_cancel₀ _ (mpos P).ne']

theorem vertex_count : Fintype.card (SpiderVert P.k) = 1 + 2 * (4 * P.k - 1 + 1) := by
  rw [← Fintype.card_congr (vertices P.k)]
  simp only [Branch, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  have := P.hk
  omega

private theorem large : 3 ≤ (univ : Finset (SpiderVert P.k)).card := by
  rw [card_univ, vertex_count P]; omega

abbrev graph := queryGraph (floorSpiderProblem P)

theorem spider_edges (x y : SpiderVert P.k) :
    (graph P).Adj x y ↔ ∃ r, (x = hub ∧ y = top r) ∨ (x = top r ∧ y = tip r) ∨
      (y = hub ∧ x = top r) ∨ (y = top r ∧ x = tip r) := by
  cases x <;> cases y <;> simp [queryGraph, CrossAdj, floorSpiderProblem, parent, eq_comm]

private theorem hub_adj (r : Branch P.k) : (graph P).Adj hub (top r) :=
  ⟨by simp, Or.inl ⟨by simp, rfl⟩⟩

private theorem tip_adj (r : Branch P.k) : (graph P).Adj (top r) (tip r) :=
  ⟨by simp, Or.inl ⟨by simp, rfl⟩⟩

private theorem connected : (graph P).Connected := by
  have h : ∀ x, (graph P).Reachable hub x := by
    rintro (_ | r | r)
    · exact .rfl
    · exact (hub_adj P r).reachable
    · exact (hub_adj P r).reachable.trans (tip_adj P r).reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem spider_tree : (graph P).IsTree := by
  classical
  have hc := connected P
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let V := (univ : Finset (SpiderVert P.k)).erase hub
  have he : (graph P).edgeFinset ⊆ V.image (fun v => s(parent v, v)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have h : (graph P).Adj x y := mem_edgeFinset.mp he
      rcases h.2 with ⟨hy, rfl⟩ | ⟨hx, rfl⟩
      · exact mem_image.mpr ⟨y, by simp [V, hy], rfl⟩
      · exact mem_image.mpr ⟨x, by simp [V, hx], Sym2.eq_swap⟩
  have hle := (card_le_card he).trans card_image_le
  have hn := large P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [V, card_erase_of_mem (mem_univ _), edgeFinset, Set.toFinset_card, card_univ] at hle hn
  omega

private def level : SpiderVert k → ℕ
  | hub => 2
  | top none => 1
  | tip none => 0
  | top (some _) => 3
  | tip (some _) => 4

private theorem level_walk {x y : SpiderVert P.k} (w : (graph P).Walk x y) :
    level y ≤ level x + w.length := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    have hstep : level y ≤ level x + 1 := by
      obtain ⟨r, hr⟩ := (spider_edges P x y).mp h
      rcases hr with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> cases r <;> simp [level]
    rw [Walk.length_cons]; omega

theorem spider_diameter : (graph P).diam = 4 := by
  have hc := connected P
  have h : ∀ x, (graph P).dist hub x ≤ 2 := by
    rintro (_ | r | r)
    · simp
    · rw [dist_eq_one_iff_adj.mpr (hub_adj P r)]; decide
    · exact hc.dist_triangle.trans (add_le_add (dist_eq_one_iff_adj.mpr (hub_adj P r)).le
        (dist_eq_one_iff_adj.mpr (tip_adj P r)).le)
  apply le_antisymm
  · obtain ⟨x, y, he⟩ := exists_dist_eq_diam (G := graph P)
    rw [← he]
    exact hc.dist_triangle.trans (add_le_add (dist_comm.trans_le (h x)) (h y))
  · let r : P.Arm := .inl ⟨0, by have := P.hk; omega⟩
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip none) (tip (some r))
    have hl := level_walk P w
    rw [hw] at hl
    exact le_trans (by simpa [level] using hl)
      (dist_le_diam (connected_iff_ediam_ne_top.mp hc) (u := tip none) (v := tip (some r)))

/-! ## Raw products and the strict matching budget -/

theorem seed_raw : raw P seed = 1 / 2 := by
  have := mpos P
  simp [raw, seed, parent, q]
  field_simp

theorem seed_cost : (floorSpiderProblem P).card seed = 1 := by
  change max 1 (raw P seed) = _
  rw [seed_raw]; norm_num

theorem root_raw : raw P univ = P.X_final := by
  have hm := mpos P
  simp only [raw, mem_univ, ↓reduceIte]
  rw [← (vertices P.k).prod_comp, Fintype.prod_option, Fintype.prod_sum_type]
  change P.M * ((∏ r : Option P.Arm, q P (top r)) * ∏ r : Option P.Arm, q P (tip r)) = _
  rw [Fintype.prod_option, Fintype.prod_option, q, q, one_mul, ← mul_assoc, ← mul_assoc,
    show P.M * (1 / (2 * P.M)) = 1 / 2 by field_simp, mul_assoc, ← prod_mul_distrib]
  unfold Instance.X_final Instance.X
  congr 1
  apply prod_congr rfl
  intro r _
  obtain ⟨hl, hu, _⟩ := P.arm_bounds r
  exact mul_div_cancel₀ _ (show P.a r ≠ 0 by linarith)

theorem root_cost : (floorSpiderProblem P).card univ = 1 := by
  change max 1 (raw P univ) = _
  rw [root_raw, max_eq_left P.X_final_lt_one.le]

private theorem nonseed_direct {x y : SpiderVert P.k} (h : (floorSpiderProblem P).Adj x y)
    (hne : ({x, y} : Finset _) ≠ seed) : P.M / P.H < raw P {x, y} := by
  obtain ⟨hy, rfl⟩ := h
  match y with
  | hub => exact (hy rfl).elim
  | top none => exact (hne rfl).elim
  | tip none => simpa [raw, parent, q] using P.nonseed_pairs.1
  | top (some r) => simpa [raw, parent, q] using (P.nonseed_pairs.2 r).1
  | tip (some r) => simpa [raw, parent, q, mul_div_assoc] using (P.nonseed_pairs.2 r).2

theorem nonseed_cost {e : Finset (SpiderVert P.k)} (he : EdgeWithin (floorSpiderProblem P) univ e)
    (hne : e ≠ seed) : P.U + P.ε / 20 - 1 < P.M / P.H ∧ P.M / P.H < (floorSpiderProblem P).card e := by
  refine ⟨by simpa [max_eq_left P.X_final_lt_one.le] using P.residual_budget.2, ?_⟩
  apply lt_of_lt_of_le _ (le_max_right 1 (raw P e))
  obtain ⟨x, _, y, _, _, hxy, rfl⟩ := he
  rcases hxy with h | h
  · exact nonseed_direct P h hne
  · rw [pair_comm] at hne ⊢
    exact nonseed_direct P h hne

theorem active_seed {cap : ℚ} (hl : 2 < cap) (hu : cap ≤ P.M / P.H) :
    activeEdges (floorSpiderProblem P) univ cap = {seed} := by
  ext e
  rw [mem_activeEdges, root_cost, mem_singleton]
  constructor
  · rintro ⟨he, h⟩
    by_contra hn
    obtain ⟨h₁,h₂⟩ := nonseed_cost P he hn
    linarith
  · rintro rfl
    rw [seed_cost]
    exact ⟨⟨hub, mem_univ _, top none, mem_univ _, by simp, (hub_adj P none).2, rfl⟩, by linarith⟩

/-- Exact maximum, not merely an upper bound on the number of cherries of feasible plans. -/
def ExactBudget (cap : ℚ) (n : ℕ) : Prop :=
  IsGreatest {m | ∃ es, AffordableMatching (floorSpiderProblem P) univ cap es ∧ es.length = m} n

theorem budget_one {cap : ℚ} (hl : 2 < cap) (hu : cap ≤ P.M / P.H) :
    ExactBudget P cap 1 := by
  have ha := active_seed P hl hu
  constructor
  · refine ⟨[seed], ⟨by simp, by simp [ha], ?_⟩, rfl⟩
    simp [root_cost, seed_cost]; linarith
  · rintro _ ⟨_ | ⟨e, _ | ⟨f, es⟩⟩, ⟨hd, he, _⟩, rfl⟩
    · simp
    · simp
    have h₁ : e = seed := by simpa [ha] using he e (by simp)
    have h₂ : f = seed := by simpa [ha] using he f (by simp)
    have hd' := (List.pairwise_cons.mp hd).1 f (by simp)
    simp [h₁, h₂, seed] at hd'

theorem hD_eq_one : ExactBudget P P.U 1 ∧ ExactBudget P (P.U + P.ε / 20) 1 := by
  obtain ⟨hl, hu, h₁, h₂⟩ := P.threshold_bounds
  have hb := h₁.trans h₂
  exact ⟨budget_one P hl (hu.trans hb).le, budget_one P (hl.trans hu) hb.le⟩

theorem forced_seed_below_barrier {t : JoinTree (SpiderVert P.k)}
    (ht : IsValidPlan (floorSpiderProblem P) t)
    (hcost : COut (floorSpiderProblem P) t < P.M / P.H) :
    cherries t = [seed] ∧ (cherries t).length = 1 ∧ ¬ IsBushy t := by
  obtain ⟨hl, hu, h₁, h₂⟩ := P.threshold_bounds
  have ha := active_seed P (hl.trans (hu.trans (h₁.trans h₂))) le_rfl
  have hd : decideSearch (floorSpiderProblem P) univ (P.M / P.H) = .linearOnly := by
    have hno : ¬ (affordablePairs (floorSpiderProblem P) univ (P.M / P.H)).Nonempty := by
      rintro ⟨⟨a,b⟩, hab⟩
      obtain ⟨⟨ha',hb'⟩,hd,_⟩ := mem_affordablePairs.mp hab
      rw [ha, mem_singleton] at ha' hb'
      simp [ha', hb', seed] at hd
    rw [decideSearch, ite_eq_left (large P), ite_eq_left (ha.symm ▸ singleton_nonempty seed),
      ite_eq_right hno]
  have hn : ∀ X, 0 ≤ (floorSpiderProblem P).card X := fun X =>
    le_trans zero_le_one (le_max_left 1 (raw P X))
  obtain ⟨e, he, hc⟩ := linearOnly_unique_active hn hd (on_univ_iff_valid.mpr ht) hcost
  rw [ha, mem_singleton] at he
  simp [hc, he, bushy_iff_two_cherries]

theorem forced_seed {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t)
    (hcost : COut (floorSpiderProblem P) t < P.U + P.ε / 20) :
    cherries t = [seed] ∧ (cherries t).length = 1 ∧ ¬ IsBushy t := by
  obtain ⟨_, _, h₁, h₂⟩ := P.threshold_bounds
  exact forced_seed_below_barrier P ht (hcost.trans (h₁.trans h₂))

/-! ## Exactly which caterpillars can start at the seed? -/

def Closed (S : Finset (SpiderVert k)) : Prop := ∀ v ∈ S, parent v ∈ S

private theorem closed_seed : Closed (seed (k := k)) := by
  intro v hv
  simp only [seed, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [seed, parent]

private theorem Closed.extend {S : Finset (SpiderVert k)} (hc : Closed S)
    {v} (h : parent v ∈ S) : Closed (insert v S) := by
  intro x hx
  apply mem_insert_of_mem
  rcases mem_insert.mp hx with rfl | hx
  · exact h
  exact hc x hx

private theorem raw_step {S : Finset (SpiderVert P.k)} (hc : Closed S)
    {v} (hv : v ∉ S) (hp : parent v ∈ S) : raw P (insert v S) = raw P S * q P v := by
  rw [raw, prod_insert hv, ite_eq_left (mem_insert_of_mem hp), mul_comm, raw]
  congr 1
  exact prod_congr rfl fun x hx => by simp [hc x hx]

/-- The suffix ranges over exactly the unabsorbed vertices; a parent cannot come
later than its child. For an ordinary tip this enforces its own top, not just any top. -/
structure Absorption (S : Finset (SpiderVert k)) (xs : List (SpiderVert k)) : Prop where
  unique : xs.Nodup
  remaining : ∀ v, v ∈ xs ↔ v ∉ S
  precedence : xs.Pairwise (fun v w => parent v ≠ w)

private theorem Absorption.next {S : Finset (SpiderVert k)} {x xs}
    (h : Absorption S (x :: xs)) (hh : hub ∈ S) :
    x ∉ S ∧ parent x ∈ S ∧ Absorption (insert x S) xs := by
  obtain ⟨hn, hu⟩ := List.nodup_cons.mp h.unique
  obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h.precedence
  have hx := (h.remaining x).mp (List.mem_cons_self ..)
  refine ⟨hx, ?_, hu, ?_, ht⟩
  · by_contra hn'
    rcases List.mem_cons.mp ((h.remaining _).mpr hn') with he | he
    · cases x <;> simp_all [parent]
    exact hp _ he rfl
  intro v
  have he := h.remaining v
  by_cases hv : v = x
  · subst v; simp [hn]
  simpa [hv] using he

private theorem base_on {u : JoinTree (SpiderVert P.k)} {ys}
    (h : On (floorSpiderProblem P) univ (caterpillar u ys)) :
    On (floorSpiderProblem P) u.leafSet u := by
  induction ys generalizing u with
  | nil => exact ⟨rfl, h.2⟩
  | cons x ys ih => exact (joinChildren (ih (u := join u (leaf x)) h)).1

private theorem extract {b : JoinTree (SpiderVert P.k)} (hc : Closed b.leafSet)
    {xs} (ht : On (floorSpiderProblem P) univ (caterpillar b xs)) :
    Absorption b.leafSet xs := by
  induction xs generalizing b with
  | nil =>
    have he : b.leafSet = univ := ht.1
    exact ⟨by simp, by simp [he], by simp⟩
  | cons x xs ih =>
    have hn := ht.2.1
    rw [caterpillar_leaves, List.nodup_append] at hn
    have hx : x ∉ b.leafSet := fun hm => hn.2.2 _ (List.mem_toFinset.mp hm) x
      (List.mem_cons_self ..) rfl
    have hcross := (base_on P (u := join b (leaf x)) (ys := xs) ht).2.2.1
    rw [leafSet_leaf] at hcross
    obtain ⟨v,hv,y,hy,ha⟩ := hcross
    obtain rfl : y = x := mem_singleton.mp hy
    have hp : parent y ∈ b.leafSet := by
      rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hv
      exact (hx (hc v hv)).elim
    have he : (join b (leaf y)).leafSet = insert y b.leafSet := by simp
    have hrest := ih (b := join b (leaf y)) (he ▸ hc.extend hp) ht
    rw [he] at hrest
    refine ⟨hn.2.1, ?_, List.pairwise_cons.mpr ⟨?_, hrest.precedence⟩⟩
    · intro v; rw [List.mem_cons, hrest.remaining, mem_insert]; grind
    · rintro w hw rfl
      exact (hrest.remaining _).mp hw (mem_insert_of_mem hp)

private theorem realize {b : JoinTree (SpiderVert P.k)} (hc : Closed b.leafSet)
    (hh : hub ∈ b.leafSet) (hb : On (floorSpiderProblem P) b.leafSet b)
    {xs} (ha : Absorption b.leafSet xs) :
    On (floorSpiderProblem P) univ (caterpillar b xs) ∧
    COut (floorSpiderProblem P) (caterpillar b xs) =
      COut (floorSpiderProblem P) b + charges (raw P b.leafSet) (xs.map (q P)) := by
  induction xs generalizing b with
  | nil =>
    have he : b.leafSet = univ := eq_univ_of_forall fun x => by simpa using ha.remaining x
    exact ⟨⟨he, hb.2⟩, by simp [charges]⟩
  | cons x xs ih =>
    obtain ⟨hx, hp, hs⟩ := ha.next hh
    have he : (join b (leaf x)).leafSet = insert x b.leafSet := by simp
    have hnew : On (floorSpiderProblem P) (join b (leaf x)).leafSet (join b (leaf x)) := by
      refine ⟨rfl, ?_, ⟨?_, hb.2.2, trivial⟩⟩
      · rw [leaves_join, List.nodup_append]
        refine ⟨hb.2.1, by simp, ?_⟩
        rintro v hv w hw rfl
        obtain rfl : v = x := by simpa using hw
        exact hx (List.mem_toFinset.mpr hv)
      · refine ⟨parent x, hp, x, by simp, Or.inl ⟨?_, rfl⟩⟩
        rintro rfl; exact hx hh
    obtain ⟨hon, hcost⟩ := ih (he ▸ hc.extend hp) (he ▸ mem_insert_of_mem hh) hnew (he ▸ hs)
    refine ⟨hon, ?_⟩
    rw [caterpillar_cons, hcost, he, raw_step P hc hx hp, List.map_cons, charges,
      COut_join, leafSet_leaf, union_singleton, COut_leaf]
    change max 1 (raw P (insert x b.leafSet)) + _ + _ + _ = _
    rw [raw_step P hc hx hp]; ring

theorem absorption_valid (xs : List (SpiderVert P.k)) (ha : Absorption seed xs) :
    IsValidPlan (floorSpiderProblem P) (caterpillar (join (leaf hub) (leaf (top none))) xs) ∧
      COut (floorSpiderProblem P) (caterpillar (join (leaf hub) (leaf (top none))) xs) =
        seededCost (xs.map (q P)) := by
  let b : JoinTree (SpiderVert P.k) := join (leaf hub) (leaf (top none))
  have he : b.leafSet = seed := by simp [b, seed]
  have hb : On (floorSpiderProblem P) b.leafSet b := by
    refine ⟨rfl, by simp [b], ⟨?_, trivial, trivial⟩⟩
    exact ⟨hub, by simp, top none, by simp, (hub_adj P none).2⟩
  have hc : COut (floorSpiderProblem P) b = 1 := by
    simpa [b, seed] using seed_cost P
  obtain ⟨hon, hcost⟩ := realize P (he.symm ▸ closed_seed) (by rw [he]; simp [seed]) hb
    (he.symm ▸ ha)
  rw [hc, he, seed_raw] at hcost
  exact ⟨on_univ_iff_valid.mp hon, hcost⟩

theorem seeded_absorption {t : JoinTree (SpiderVert P.k)}
    (ht : IsValidPlan (floorSpiderProblem P) t) (hs : cherries t = [seed]) :
    ∃ a b xs, seed = ({a, b} : Finset (SpiderVert P.k)) ∧ Absorption seed xs ∧
      IsValidPlan (floorSpiderProblem P) (caterpillar (join (leaf a) (leaf b)) xs) ∧
      COut (floorSpiderProblem P) (caterpillar (join (leaf a) (leaf b)) xs) =
        COut (floorSpiderProblem P) t ∧ COut (floorSpiderProblem P) t = seededCost (xs.map (q P)) := by
  obtain ⟨a,b,xs,he,hon,hc⟩ := uniqueCherry_caterpillar (on_univ_iff_valid.mpr ht) hs
  let u := join (leaf a) (leaf b)
  have hu : u.leafSet = seed := by simp [u, he]
  have hclosed : Closed u.leafSet := hu.symm ▸ closed_seed
  have ha := extract P hclosed hon
  refine ⟨a,b,xs,he,hu ▸ ha,on_univ_iff_valid.mp hon,hc,?_⟩
  have hb := base_on P hon
  have hh : hub ∈ u.leafSet := by rw [hu]; simp [seed]
  have hcost := (realize P hclosed hh hb ha).2
  have hu' : COut (floorSpiderProblem P) u = 1 := by
    simp [u, ← he, seed_cost]
  rw [hu', hu, seed_raw] at hcost
  exact hc.symm.trans hcost

/-! ## Pulling the dummy and then one arm per recursive step -/

private theorem remove_one {v : SpiderVert k} {l r : List (SpiderVert k)}
    (hn : (l ++ v :: r).Nodup) :
    (l ++ r).Sublist (l ++ v :: r) ∧ ∀ x, x ∈ l ++ r ↔ x ≠ v ∧ x ∈ l ++ v :: r := by
  have hsub : (l ++ r).Sublist (l ++ v :: r) := (List.Sublist.refl r).cons v |>.append_left l
  have hnot : v ∉ l ++ r := by
    obtain ⟨_, h, hd⟩ := List.nodup_append.mp hn
    exact fun hm => (List.mem_append.mp hm).elim
      (fun hv => hd v hv v (List.mem_cons_self ..) rfl) (List.nodup_cons.mp h).1
  refine ⟨hsub, fun x => ⟨fun hx => ⟨?_, hsub.subset hx⟩, ?_⟩⟩
  · exact fun he => hnot (he ▸ hx)
  rintro ⟨hne, hx⟩
  simpa [hne] using hx

private structure Rest (done : List P.Arm) (ys : List (SpiderVert P.k)) : Prop where
  unique : ys.Nodup
  precedence : ys.Pairwise (fun v w => parent v ≠ w)
  remaining : ∀ v, v ∈ ys ↔ ∃ r ∉ done, v = top (some r) ∨ v = tip (some r)

private theorem begin_arms {xs : List (SpiderVert P.k)} (h : Absorption seed xs) :
    ∃ ys, Rest P [] ys ∧ seededCost (1 :: ys.map (q P)) ≤ seededCost (xs.map (q P)) := by
  have hd := (h.remaining (tip none)).mpr (by simp [seed])
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hd
  obtain ⟨hs,hm⟩ := remove_one h.unique
  refine ⟨l ++ r, ⟨h.unique.sublist hs, h.precedence.sublist hs, ?_⟩, ?_⟩
  · intro v; rw [hm, h.remaining]
    rcases v with (_ | (_ | _) | (_ | _)) <;> simp [seed]
  simpa only [List.map_append, List.map_cons, q] using pull_dummy (l.map (q P)) (r.map (q P))

private theorem q_pos (v : SpiderVert P.k) : 0 < q P v :=
  (lt_div_iff₀ (mpos P)).mp (selectivity_bounds P v).1 |>.trans_le' (by simp)

private theorem finish_arms (done : List P.Arm) (hd : done.Nodup)
    (ys : List (SpiderVert P.k)) (h : Rest P done ys) :
    ∃ xs : List P.Arm, xs.Nodup ∧ xs.toFinset = univ ∧
      seededCost (1 :: xs.flatMap P.armSteps) ≤
        seededCost ((1 :: done.flatMap P.armSteps) ++ ys.map (q P)) := by
  cases ys with
  | nil =>
    refine ⟨done, hd, eq_univ_of_forall (fun r => ?_), by simp⟩
    by_contra hn
    exact List.not_mem_nil ((h.remaining (top (some r))).mpr
      ⟨r, by simpa using hn, Or.inl rfl⟩)
  | cons x ys =>
    obtain ⟨r, hr, hx⟩ := (h.remaining x).mp (List.mem_cons_self ..)
    have hx' : x = top (some r) := by
      rcases hx with he | rfl
      · exact he
      have ht := (h.remaining (top (some r))).mpr ⟨r, hr, Or.inl rfl⟩
      have hm : top (some r) ∈ ys := by simpa using ht
      exact ((List.pairwise_cons.mp h.precedence).1 _ hm rfl).elim
    subst x
    have ht := (h.remaining (tip (some r))).mpr ⟨r, hr, Or.inr rfl⟩
    have hm : tip (some r) ∈ ys := by simpa using ht
    obtain ⟨l,u,rfl⟩ := List.mem_iff_append.mp hm
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp h.unique
    obtain ⟨hs,he⟩ := remove_one hu
    have hrst : Rest P (done ++ [r]) (l ++ u) := by
      refine ⟨hu.sublist hs, (List.pairwise_cons.mp h.precedence).2.sublist hs, ?_⟩
      intro v; rw [he]
      have hv : v ∈ l ++ tip (some r) :: u ↔
          v ≠ top (some r) ∧ v ∈ top (some r) :: (l ++ tip (some r) :: u) := by
        by_cases heq : v = top (some r)
        · subst v; simp [hn]
        simp [heq]
      rw [hv, h.remaining]
      rcases v with (_ | (_ | a) | (_ | a)) <;> simp [and_comm]
    have hd' : (done ++ [r]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hd, by simp, ?_⟩
      rintro x hx y hy rfl
      exact hr ((List.mem_singleton.mp hy) ▸ hx)
    obtain ⟨xs, hu', hall, hle⟩ := finish_arms (done ++ [r]) hd' (l ++ u) hrst
    refine ⟨xs, hu', hall, hle.trans ?_⟩
    have hpos : ∀ z ∈ l.map (q P), 0 < z := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact q_pos P w
    simpa [List.flatMap_append, Instance.armSteps, q] using
      P.pull_after_completed done hd r hr (l.map (q P)) (u.map (q P)) hpos
termination_by ys.length
decreasing_by subst_vars; simp

theorem normalize_absorption {ys : List (SpiderVert P.k)} (h : Absorption seed ys) :
    ∃ π : P.Order, P.wholeArmCost π ≤ seededCost (ys.map (q P)) := by
  obtain ⟨zs, hr, hd⟩ := begin_arms P h
  obtain ⟨xs, hn, hu, hc⟩ := finish_arms P [] (by simp) zs hr
  obtain ⟨π, _, he⟩ := P.order_of_list xs hn hu
  refine ⟨π, ?_⟩
  rw [← he]
  exact hc.trans hd

def armVertices (r : P.Arm) : List (SpiderVert P.k) := [top (some r), tip (some r)]

def wholeList (xs : List P.Arm) := tip none :: xs.flatMap (armVertices P)

def wholeTree (xs : List P.Arm) :=
  caterpillar (join (leaf hub) (leaf (top none))) (wholeList P xs)

private theorem mem_armVertices (xs : List P.Arm) (v : SpiderVert P.k) :
    v ∈ xs.flatMap (armVertices P) ↔ ∃ r ∈ xs, v = top (some r) ∨ v = tip (some r) := by
  simp only [List.mem_flatMap, armVertices, List.mem_cons, List.not_mem_nil, or_false]

private theorem whole_absorption (xs : List P.Arm) (hn : xs.Nodup) (hu : xs.toFinset = univ) :
    Absorption seed (wholeList P xs) := by
  have h : (xs.flatMap (armVertices P)).Pairwise (fun v w => v ≠ w ∧ parent v ≠ w) := by
    clear hu
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨by simp [armVertices, parent], ih hxs, ?_⟩
      intro v hv w hw
      obtain ⟨r, hr, hw⟩ := (mem_armVertices P xs w).mp hw
      have hne : x ≠ r := fun he => hx (he.symm ▸ hr)
      simp only [armVertices, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [parent, hne]
  have hp : (wholeList P xs).Pairwise (fun v w => v ≠ w ∧ parent v ≠ w) := by
    refine List.pairwise_cons.mpr ⟨?_, h⟩
    intro w hw
    obtain ⟨r, _, rfl | rfl⟩ := (mem_armVertices P xs w).mp hw <;> simp [parent]
  refine ⟨hp.imp (fun h => h.1), ?_, hp.imp (fun h => h.2)⟩
  have hall (r : P.Arm) : r ∈ xs := List.mem_toFinset.mp (by rw [hu]; simp)
  intro v
  rw [wholeList, List.mem_cons, mem_armVertices]
  rcases v with (_ | (_ | _) | (_ | _)) <;> simp [seed, hall]

theorem wholeTree_valid (xs : List P.Arm) (hn : xs.Nodup) (hu : xs.toFinset = univ) :
    IsValidPlan (floorSpiderProblem P) (wholeTree P xs) ∧
      COut (floorSpiderProblem P) (wholeTree P xs) = seededCost (1 :: xs.flatMap P.armSteps) := by
  obtain ⟨hv, hc⟩ := absorption_valid P _ (whole_absorption P xs hn hu)
  rw [wholeList, List.map_cons, List.map_flatMap] at hc
  exact ⟨hv, hc⟩

theorem realize_order (π : P.Order) :
    ∃ xs : List P.Arm, xs.toFinset = univ ∧ xs.Pairwise (fun r u => π r < π u) ∧
      IsValidPlan (floorSpiderProblem P) (wholeTree P xs) ∧
      COut (floorSpiderProblem P) (wholeTree P xs) = P.wholeArmCost π := by
  obtain ⟨xs, hu, hp, hc⟩ := P.wholeArmCost_realized π
  have hn : xs.Nodup := hp.imp fun h eq => (ne_of_lt h) (congrArg π eq)
  obtain ⟨hv, he⟩ := wholeTree_valid P xs hn hu
  exact ⟨xs, hu, hp, hv, he.trans hc⟩

theorem normalize_tree {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t)
    (hs : cherries t = [seed]) :
    ∃ (π : P.Order) (xs : List P.Arm), xs.toFinset = univ ∧ xs.Pairwise (fun r u => π r < π u) ∧
      IsValidPlan (floorSpiderProblem P) (wholeTree P xs) ∧
      COut (floorSpiderProblem P) (wholeTree P xs) = P.wholeArmCost π ∧
      P.wholeArmCost π ≤ COut (floorSpiderProblem P) t := by
  obtain ⟨_, _, ys, _, ha, _, _, he⟩ := seeded_absorption P ht hs
  obtain ⟨π, hle⟩ := normalize_absorption P ha
  obtain ⟨xs, hu, hp, hv, hc⟩ := realize_order P π
  exact ⟨π, xs, hu, hp, hv, hc, hle.trans_eq he.symm⟩

/-! ## Decision and approximation on unrestricted valid plans -/

/-- The gap holds strictly even at the upper endpoint. -/
theorem strict_no (hn : ¬ P.HasPartition) {t : JoinTree (SpiderVert P.k)}
    (ht : IsValidPlan (floorSpiderProblem P) t) :
    P.U + P.ε / 20 < COut (floorSpiderProblem P) t := by
  by_contra! h
  obtain ⟨_, _, h₁, h₂⟩ := P.threshold_bounds
  have hs := forced_seed_below_barrier P ht (h.trans_lt (h₁.trans h₂))
  obtain ⟨π, _, _, _, _, _, hle⟩ := normalize_tree P ht hs.1
  exact (P.no_cost hn π).not_ge (hle.trans h)

/-- Finite minimization over the permutations suffices for the unrestricted optimum. -/
theorem optimum_whole : ∃ xs, IsOptimalPlan (floorSpiderProblem P) (wholeTree P xs) := by
  let arms := (univ : Finset P.Arm).toList
  let cost := fun xs => COut (floorSpiderProblem P) (wholeTree P xs)
  have hn : arms.permutations.toFinset.Nonempty :=
    ⟨arms, List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩
  obtain ⟨xs, hx, hmin⟩ := exists_min_image _ cost hn
  have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hx)
  have hnd := hperm.symm.nodup (nodup_toList _)
  have hfull : xs.toFinset = univ := by ext; simp [hperm.mem_iff, arms]
  obtain ⟨hv, hc⟩ := wholeTree_valid P xs hnd hfull
  refine ⟨xs, hv, ?_⟩
  intro t ht
  by_cases h : COut (floorSpiderProblem P) t < P.M / P.H
  · obtain ⟨π, ys, hu, hp, _, he, hl⟩ := normalize_tree P ht (forced_seed_below_barrier P ht h).1
    have hy : ys.Nodup := hp.imp fun h eq => (ne_of_lt h) (congrArg π eq)
    have hmem : ys ∈ arms.permutations.toFinset := by
      rw [List.mem_toFinset, List.mem_permutations]
      simpa only [hu] using (List.toFinset_toList hy).symm
    exact (hmin ys hmem).trans (he.trans_le hl)
  obtain ⟨π, _, hπ⟩ := P.order_of_list xs hnd hfull
  rw [hc, hπ]
  exact (P.wholeArmCost_upper π).trans (P.threshold_bounds.2.2.2.le.trans (le_of_not_gt h))

/-- The decision threshold is the rounded value, not the unrounded baseline. -/
abbrev _root_.JoinOrder.FloorPhase.Instance.threshold (inst : Instance) := inst.U

theorem theorem_3_3_complete : P.HasPartition ↔
    ∃ t : JoinTree (SpiderVert P.k), IsValidPlan (floorSpiderProblem P) t ∧
      COut (floorSpiderProblem P) t < P.threshold := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := P.yes_cost h
    obtain ⟨xs, _, _, hv, hc⟩ := realize_order P π
    exact ⟨_, hv, hc.trans_lt hπ⟩
  rintro ⟨t, ht, hc⟩
  exact by_contra fun hn => (strict_no P hn ht).not_ge (hc.trans P.threshold_bounds.2.1).le

theorem gap_decision {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t)
    (happrox : ∀ u, IsValidPlan (floorSpiderProblem P) u →
      COut (floorSpiderProblem P) t ≤ (1 + P.ε_app) * COut (floorSpiderProblem P) u) :
    P.HasPartition ↔ COut (floorSpiderProblem P) t < P.U + P.ε / 20 := by
  constructor
  · intro h
    obtain ⟨u, hu, hc⟩ := (theorem_3_3_complete P).mp h
    exact (happrox u hu).trans_lt ((mul_lt_mul_of_pos_left hc
      (by linarith [P.fptas_gap.1] : 0 < 1 + P.ε_app)).trans P.fptas_gap.2)
  intro hc
  exact by_contra fun hn => (strict_no P hn ht).not_ge hc.le

theorem fptas_COut {opt : ℚ} (ho : IsOptimumValue (floorSpiderProblem P) opt)
    {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t)
    (h : COut (floorSpiderProblem P) t ≤ (1 + P.ε_app) * opt) :
    P.HasPartition ↔ COut (floorSpiderProblem P) t < P.U + P.ε / 20 := by
  exact gap_decision P ht fun u hu => h.trans (mul_le_mul_of_nonneg_left (ho.2 u hu)
    (by linarith [P.fptas_gap.1]))

theorem proper_eq {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t) :
    properCost (floorSpiderProblem P) t = COut (floorSpiderProblem P) t - 1 := by
  rw [properCost, ht.1.2, rootCharge_of_two_le _ (le_trans (by decide : 2 ≤ 3) (large P)),
    root_cost]

theorem fptas_CProp {opt : ℚ}
    (ho : IsLeast {x | ∃ u, IsValidPlan (floorSpiderProblem P) u ∧
      properCost (floorSpiderProblem P) u = x} opt)
    {t : JoinTree (SpiderVert P.k)} (ht : IsValidPlan (floorSpiderProblem P) t)
    (h : properCost (floorSpiderProblem P) t ≤ (1 + P.ε_app) * opt) :
    P.HasPartition ↔ properCost (floorSpiderProblem P) t < P.U + P.ε / 20 - 1 := by
  rw [proper_eq P ht, sub_lt_sub_iff_right]
  apply gap_decision P ht
  intro u hu
  have hle := h.trans (mul_le_mul_of_nonneg_left (ho.2 ⟨u, hu, rfl⟩)
    (by linarith [P.fptas_gap.1]))
  rw [proper_eq P ht, proper_eq P hu] at hle
  linarith [P.fptas_gap.1]

/-! ## Explicit polynomial bounds on the reduced fractions -/

def scale (k B : ℕ) := 128 * k * (k * B + 1) ^ 2
def coeff (k : ℕ) := 128 * k ^ 2
def weightBound (k B : ℕ) := coeff k * (k * B)
def baseNat (k B : ℕ) := 16 * (4 * k + 1) * (weightBound k B + 1) ^ 2

theorem base_integer : 1 ≤ baseNat P.k P.B ∧ P.M = (baseNat P.k P.B : ℚ) := by
  constructor
  · exact Nat.succ_le_of_lt (by unfold baseNat; positivity)
  unfold Instance.M Instance.N Instance.H Instance.T baseNat weightBound coeff
  push_cast
  ring

private theorem scale_pos : 0 < scale P.k P.B := by
  have hk : 0 < P.k := by have := P.hk; omega
  unfold scale; positivity

private theorem eps_eq : P.ε = 1 / (scale P.k P.B : ℚ) := by
  simp [scale, Instance.ε, Instance.T]

private theorem alpha_eq : P.α = (coeff P.k : ℚ) * scale P.k P.B := by
  rw [Instance.α, eps_eq, div_div_eq_mul_div, div_one]
  simp [coeff]

private theorem den_le {x : ℚ} (d : ℕ) (hd : 0 < d) (z : ℤ)
    (he : x * (d : ℚ) = z) : x.den ≤ d := by
  have h : x = Rat.divInt z d := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by positivity)]
    exact he
  rw [h]
  exact Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _))

private theorem num_le {x : ℚ} {n d : ℕ} (h : 0 ≤ x) (hu : x ≤ n) (hd : x.den ≤ d) :
    x.num.natAbs ≤ n * d := by
  have he : (x.num : ℚ) = x * x.den := (div_eq_iff (by positivity)).mp x.num_div_den
  have hn : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
  have hle : (x.num.natAbs : ℚ) ≤ (n : ℚ) * d := by
    rw [hn, he]
    exact mul_le_mul hu (by exact_mod_cast hd) (by positivity) (by positivity)
  exact_mod_cast hle

def edgeBound (k B : ℕ) : ℕ :=
  let m := baseNat k B
  let d := scale k B
  1 + 2 * m ^ 2 + m + d * weightBound k B * m + (d + k * B) * m +
    coeff k * d * 2 * d * m

private theorem sel_den (v : SpiderVert P.k) : (selectivity P v).den ≤ edgeBound P.k P.B := by
  have hk : 0 < P.k := by have := P.hk; omega
  have hd := scale_pos P
  have hc : 0 < coeff P.k := by unfold coeff; positivity
  have hm : 0 < baseNat P.k P.B := (base_integer P).1
  have hm' := (base_integer P).2
  unfold edgeBound
  dsimp only
  cases v with
  | hub => simp [selectivity, q, (mpos P).ne']; omega
  | top r =>
    cases r with
    | none =>
      refine (den_le (2 * baseNat P.k P.B ^ 2) (by positivity) 1 ?_).trans (by omega)
      rw [selectivity, q, hm']
      push_cast
      field_simp
    | some r =>
      cases r with
      | inl i =>
        refine (den_le (baseNat P.k P.B) hm (coeff P.k * P.p i) ?_).trans (by omega)
        rw [selectivity, q, Instance.a, alpha_eq, eps_eq, hm']
        push_cast
        field_simp
      | inr j =>
        have hj : P.target j ≤ P.k * P.B := Nat.mul_le_mul_right P.B (by have := j.isLt; omega)
        have hb := Nat.mul_le_mul_right (baseNat P.k P.B) (Nat.add_le_add_left hj (scale P.k P.B))
        refine (den_le ((scale P.k P.B + P.target j) * baseNat P.k P.B)
          (by positivity) (2 * scale P.k P.B) ?_).trans (by omega)
        rw [selectivity, q, Instance.a, Instance.Y, eps_eq, hm']
        push_cast
        field_simp
  | tip r =>
    cases r with
    | none =>
      refine (den_le (baseNat P.k P.B) hm 1 ?_).trans (by omega)
      rw [selectivity, q, hm']
      push_cast
      field_simp
    | some r =>
      cases r with
      | inl i =>
        have hi : 0 < P.p i := by have := P.lo i; omega
        have hle : P.p i ≤ P.k * P.B := by
          apply le_trans _ (Nat.le_mul_of_pos_left P.B hk)
          have := P.hi i; omega
        have hw : coeff P.k * P.p i ≤ weightBound P.k P.B := Nat.mul_le_mul_left _ hle
        have hb := Nat.mul_le_mul_right (baseNat P.k P.B) (Nat.mul_le_mul_left (scale P.k P.B) hw)
        refine (den_le (scale P.k P.B * (coeff P.k * P.p i) * baseNat P.k P.B)
          (by positivity) (scale P.k P.B + P.p i) ?_).trans (by omega)
        rw [selectivity, q, Instance.a, Instance.t, Instance.z, eps_eq, alpha_eq, hm']
        push_cast
        field_simp
      | inr j =>
        refine (den_le (coeff P.k * scale P.k P.B * 2 * scale P.k P.B * baseNat P.k P.B)
          (by positivity) (((coeff P.k : ℤ) * scale P.k P.B + 1) * (scale P.k P.B + P.target j))
          ?_).trans (by omega)
        rw [selectivity, q, Instance.a, Instance.Y, Instance.t, Instance.z, eps_eq, alpha_eq, hm']
        push_cast
        field_simp

theorem selectivity_unary (v : SpiderVert P.k) :
    (selectivity P v).num.natAbs ≤ edgeBound P.k P.B ∧
    (selectivity P v).den ≤ edgeBound P.k P.B := by
  have h := sel_den P v
  obtain ⟨hl,hu⟩ := selectivity_bounds P v
  exact ⟨by simpa using num_le (n := 1) hl.le (by simpa using hu) h, h⟩

theorem threshold_unary :
    P.U.num.natAbs ≤ baseNat P.k P.B * (64 * scale P.k P.B) ∧ P.U.den ≤ 64 * scale P.k P.B := by
  have hd := scale_pos P
  have hden : P.U.den ≤ 64 * scale P.k P.B := by
    refine den_le _ (by positivity) (⌈P.C₀ / (P.ε / 64)⌉ + 8) ?_
    rw [Instance.U, eps_eq]
    push_cast
    field_simp
    ring
  obtain ⟨hl, h₁, h₂, h₃⟩ := P.threshold_bounds
  refine ⟨num_le (by linarith) ?_ hden, hden⟩
  rw [← (base_integer P).2]
  linarith [P.nonseed_pairs.1]

theorem approximation_unary : 0 < P.ε_app ∧
    1 / P.ε_app ≤ ((40 * scale P.k P.B * (baseNat P.k P.B + 1) : ℕ) : ℚ) := by
  obtain ⟨hl, h₁, h₂, h₃⟩ := P.threshold_bounds
  have hle : P.U ≤ P.M := by linarith [P.nonseed_pairs.1]
  have hd := scale_pos P
  refine ⟨P.fptas_gap.1, ?_⟩
  rw [Instance.ε_app, eps_eq]
  push_cast
  rw [← (base_integer P).2, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℚ) (scale P.k P.B))]

end JoinOrder.FloorPhaseComplete

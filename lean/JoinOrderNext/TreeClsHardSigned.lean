import JoinOrder.StrongHardnessComplete
import JoinOrderNext.TreeClsGraphDefs

/-! # Exact two-edge-leg trees and the signed-additive reduction

The graph is the undirected query graph. A rooted orientation is used only to assign
one weight to each unordered edge. The objective charges joins, including the root,
but not leaves. -/

namespace JoinOrder.TreeClsHard

open Finset QueryGraph StrongHardnessComplete
open scoped Classical
noncomputable section

section Rooted

variable {R : Type} [Fintype R] [DecidableEq R] {p : Problem R}

/-- A rooted forest, represented by directing each edge from parent to child.
The rank need only increase, not necessarily by one. -/
structure RootOrientation (p : Problem R) where
  rank : R → ℕ
  lt : ∀ {x y}, p.Adj x y → rank x < rank y
  unique : ∀ {x y v}, p.Adj x v → p.Adj y v → x = y

/-- In any connected induced support (even a singleton), exactly the top lacks an
incoming internal edge. Starting at a minimum-rank vertex, every undirected walk
stays in its directed reach: a backward step can only undo the last directed edge. -/
theorem RootOrientation.exists_top (o : RootOrientation p) {S : Finset R}
    (hc : ((queryGraph p).induce (↑S : Set R)).Connected) :
    ∃ z ∈ S, S.filter (fun v => ∃ u ∈ S, p.Adj u v) = S.erase z := by
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  obtain ⟨z, hz, hmin⟩ := S.exists_min_image o.rank ⟨a, ha⟩
  have hroot {x} (hx : x ∈ S) (hxz : p.Adj x z) : False :=
    (o.lt hxz).not_ge (hmin x hx)
  let E (x y : (↑S : Set R)) := p.Adj x.val y.val
  let root : (↑S : Set R) := ⟨z, hz⟩
  have directed (v : (↑S : Set R)) : Relation.ReflTransGen E root v := by
    have path := (SimpleGraph.reachable_iff_reflTransGen root v).mp (hc.preconnected root v)
    induction path with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      rcases hxy.2 with he | he
      · exact ih.tail he
      rcases ih.cases_tail with rfl | ⟨u, hu, hux⟩
      · exact (hroot y.property he).elim
      · have : u = y := Subtype.ext (o.unique hux he)
        exact this ▸ hu
  refine ⟨z, hz, ?_⟩
  ext v
  rw [mem_filter, mem_erase]
  constructor
  · rintro ⟨hv, u, hu, huv⟩
    exact ⟨fun h => hroot hu (h ▸ huv), hv⟩
  · rintro ⟨hne, hv⟩
    rcases (directed ⟨v, hv⟩).cases_tail with h | ⟨u, _, hu⟩
    · exact (hne (congrArg Subtype.val h)).elim
    · exact ⟨hv, u.val, u.property, hu⟩

/-- The child of a single edge is recoverable from the unordered pair. -/
theorem RootOrientation.children_pair (o : RootOrientation p) {x y} (h : p.Adj x y) :
    ({x, y} : Finset R).filter (fun v => ∃ u ∈ ({x, y} : Finset R), p.Adj u v) = {y} := by
  have hxx (v : R) : ¬ p.Adj v v := fun hv => (o.lt hv).false
  have hyx : ¬ p.Adj y x := fun hy => (o.lt h).not_ge (o.lt hy).le
  simp [filter_insert, h, hxx, hyx]

/-- Induced edges are indexed bijectively by their children, without assuming
the support is connected. -/
theorem RootOrientation.prod_edgesIn (o : RootOrientation p) {M : Type*} [CommMonoid M]
    (g : Finset R → M) (w : R → M) (hg : ∀ {x y}, p.Adj x y → g {x, y} = w y)
    (S : Finset R) : (∏ e ∈ edgesIn (queryEdges p) S, g e) =
      ∏ v ∈ S.filter (fun v => ∃ u ∈ S, p.Adj u v), w v := by
  let U := S.filter fun v => ∃ u ∈ S, p.Adj u v
  have parents (v) (hv : v ∈ U) : ∃ u ∈ S, p.Adj u v := (mem_filter.mp hv).2
  choose par hpar hadj using parents
  symm
  apply prod_bij (fun v hv => ({par v hv, v} : Finset R))
  · intro v hv
    have hne : par v hv ≠ v := fun h => (o.lt (hadj v hv)).ne (congrArg o.rank h)
    exact mem_filter.mpr ⟨mem_queryEdges.mpr ⟨_, _, hne, Or.inl (hadj v hv), rfl⟩,
      insert_subset (hpar v hv) (singleton_subset_iff.mpr (mem_filter.mp hv).1)⟩
  · intro x hx y hy he
    have hh := congrArg (fun T : Finset R => T.filter fun v => ∃ u ∈ T, p.Adj u v) he
    exact singleton_inj.mp ((o.children_pair (hadj x hx)).symm.trans
      (hh.trans (o.children_pair (hadj y hy))))
  · intro e he
    obtain ⟨hq, hs⟩ := mem_filter.mp he
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, p.Adj x y ∧ e = {x, y} := by
      obtain ⟨x, y, _, h | h, rfl⟩ := mem_queryEdges.mp hq
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, pair_comm _ _⟩
    have hy : y ∈ U := mem_filter.mpr ⟨hs (by simp), x, hs (by simp), hxy⟩
    exact ⟨y, hy, by rw [o.unique (hadj y hy) hxy]⟩
  · exact fun v hv => (hg (hadj v hv)).symm

/-- Vertex and edge masses are signed integers; unordered edges are counted once. -/
def signedCharge (p : Problem R) (a : R → ℤ) (g : Finset R → ℤ) (S : Finset R) : ℤ :=
  (∑ v ∈ S, a v) + ∑ e ∈ edgesIn (queryEdges p) S, g e

/-- Canonical edge table for rooted charges. Only query edges are used. -/
def signedEdge (p : Problem R) (a w : R → ℤ) (e : Finset R) : ℤ :=
  ∑ v ∈ e.filter (fun v => ∃ u ∈ e, p.Adj u v), (w v - a v)

theorem RootOrientation.signedEdge_pair (o : RootOrientation p) (a w : R → ℤ)
    {x y} (h : p.Adj x y) : signedEdge p a w {x, y} = w y - a y := by
  rw [signedEdge, o.children_pair h, sum_singleton]

theorem RootOrientation.signedCharge_at (o : RootOrientation p) (a w : R → ℤ)
    {S : Finset R} {z : R} (hz : z ∈ S)
    (htop : S.filter (fun v => ∃ u ∈ S, p.Adj u v) = S.erase z) :
    signedCharge p a (signedEdge p a w) S = a z + ∑ v ∈ S.erase z, w v := by
  have hsum : (∑ e ∈ edgesIn (queryEdges p) S, signedEdge p a w e) =
      ∑ v ∈ S.filter (fun v => ∃ u ∈ S, p.Adj u v), (w v - a v) := by
    apply Multiplicative.ofAdd.injective
    rw [ofAdd_sum, ofAdd_sum]
    apply o.prod_edgesIn
    exact fun h => congrArg Multiplicative.ofAdd (o.signedEdge_pair a w h)
  rw [signedCharge, hsum, htop, sum_sub_distrib, sum_erase_eq_sub (f := a) hz]
  abel

/-- On a connected support the vertex-plus-edge charge is the top mass plus
all non-top steps. In particular a singleton is charged its own vertex mass. -/
theorem RootOrientation.signedCharge_eq_rooted (o : RootOrientation p) (a w : R → ℤ)
    {S : Finset R} (hc : ((queryGraph p).induce (↑S : Set R)).Connected) :
    ∃ z ∈ S, S.filter (fun v => ∃ u ∈ S, p.Adj u v) = S.erase z ∧
      signedCharge p a (signedEdge p a w) S = a z + ∑ v ∈ S.erase z, w v := by
  obtain ⟨z, hz, ht⟩ := o.exists_top hc
  exact ⟨z, hz, ht, o.signedCharge_at a w hz ht⟩

end Rooted

section Legs

variable {s : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {p : Problem (V s L)} {f : L → Fin s}

/-- Ports increase along the spine; the last two levels are mids and tips. -/
def legOrientation (hp : p.Adj = edge f) : RootOrientation p where
  rank
    | .inl i => i.val
    | .inr (_, false) => s
    | .inr (_, true) => s + 1
  lt := by
    rintro (i | ⟨e, b⟩) (j | ⟨d, c⟩) h <;> simp [hp, edge] at h <;>
      simp [h]
    omega
  unique := by
    rintro (i | ⟨e, b⟩) (j | ⟨d, c⟩) (k | ⟨g, t⟩) hx hy <;>
      simp [hp, edge] at * <;> grind

theorem exists_top_of_connected (hp : p.Adj = edge f) {S : Finset (V s L)}
    (hc : ((queryGraph p).induce (↑S : Set (V s L))).Connected) :
    ∃ z ∈ S, S.filter (fun v => ∃ u ∈ S, edge f u v) = S.erase z := by
  simpa only [hp] using (legOrientation hp).exists_top hc

theorem prod_edgesIn_eq_prod_children (hp : p.Adj = edge f) {M : Type*} [CommMonoid M]
    (g : Finset (V s L) → M) (w : V s L → M)
    (hg : ∀ {x y}, edge f x y → g {x, y} = w y) (S : Finset (V s L)) :
    (∏ e ∈ edgesIn (queryEdges p) S, g e) =
      ∏ v ∈ S.filter (fun v => ∃ u ∈ S, edge f u v), w v := by
  simpa only [hp] using (legOrientation hp).prod_edgesIn g w (by rwa [hp]) S

end Legs

section Shapes

open TreeClsGraph

/-- Send the hub to `none` and number the two-edge legs by indexed pairs. -/
def spiderIso (u : ThreePartitionInstance) :
    queryGraph (spiderProblem u) ≃g spider2 (u.n ^ 2) where
  toFun
    | .inl _ => none
    | .inr (e, b) => some (portIndex u.n e, b)
  invFun
    | none => .inl 0
    | some (j, b) => .inr ((portIndex u.n).symm j, b)
  left_inv := by
    rintro (i | ⟨e, b⟩)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · simp
  right_inv := by rintro (_ | ⟨j, b⟩) <;> simp
  map_rel_iff' := by
    intro x y
    let f : Leg u.n → Fin 1 := fun _ => 0
    change _ ↔ (x ≠ y ∧ (edge f x y ∨ edge f y x))
    rcases x with i | ⟨e, b⟩ <;> rcases y with j | ⟨d, c⟩
    · simp [spider2, Subsingleton.elim i j]
    · simp [spider2, edge, Subsingleton.elim i (f d)]
    · simp [spider2, edge, Subsingleton.elim j (f e)]
    · cases b <;> cases c <;> simp [spider2, edge, eq_comm]

/-- The subcubic layout has port, mid and tip at levels zero, one and two. -/
def subcubicIso (u : ThreePartitionInstance) :
    queryGraph (subcubicSpiderProblem u) ≃g doubleComb (u.n ^ 2) where
  toFun
    | .inl i => (i, 0)
    | .inr (e, b) => (portIndex u.n e, if b then 2 else 1)
  invFun | (i, k) => if k = 0 then .inl i else .inr ((portIndex u.n).symm i, decide (k = 2))
  left_inv := by
    rintro (i | ⟨e, b⟩)
    · simp
    · cases b <;> simp
  right_inv := by rintro ⟨i, k⟩; fin_cases k <;> simp
  map_rel_iff' := by
    intro x y
    change _ ↔ (x ≠ y ∧ (edge (portIndex u.n) x y ∨ edge (portIndex u.n) y x))
    rcases x with i | ⟨e, b⟩ <;> rcases y with j | ⟨d, c⟩
    · simp [doubleComb, comb, SimpleGraph.pathGraph_adj, edge]; omega
    · cases c <;> simp [doubleComb, comb, SimpleGraph.pathGraph_adj, edge]
    · cases b <;> simp [doubleComb, comb, SimpleGraph.pathGraph_adj, edge, eq_comm]
    · cases b <;> cases c <;> simp [doubleComb, comb, SimpleGraph.pathGraph_adj, edge, eq_comm]

end Shapes

section Objective

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Root-inclusive signed objective. `p` supplies just the query edges and plan legality. -/
def signedCost (p : Problem R) (a : R → ℤ) (g : Finset R → ℤ) : JoinTree R → ℤ
  | .leaf _ => 0
  | .join l r => signedCharge p a g (l.leafSet ∪ r.leafSet) +
      signedCost p a g l + signedCost p a g r

/-- A unit-gap reduction with explicit unary bounds on graph size, both types
of input masses, and the decision threshold. -/
structure SignedReduction (Y : Prop) (p : Problem R) (a : R → ℤ) (g : Finset R → ℤ)
    (T N : ℕ) : Prop where
  vertices : Fintype.card R ≤ N
  vertex : ∀ v, (a v).natAbs ≤ N
  edge : ∀ e ∈ queryEdges p, (g e).natAbs ≤ N
  threshold : T ≤ N
  lower : ∀ t, IsValidPlan p t → (T : ℤ) ≤ signedCost p a g t
  yes : Y → ∃ t, IsValidPlan p t ∧ signedCost p a g t = (T : ℤ)
  no : ¬Y → ∀ t, IsValidPlan p t → (T : ℤ) + 1 ≤ signedCost p a g t

theorem SignedReduction.decision {Y : Prop} {p : Problem R} {a : R → ℤ} {g : Finset R → ℤ}
    {T N : ℕ} (h : SignedReduction Y p a g T N) :
    Y ↔ ∃ t, IsValidPlan p t ∧ signedCost p a g t ≤ (T : ℤ) := by
  constructor
  · intro hY
    obtain ⟨t, ht, he⟩ := h.yes hY
    exact ⟨t, ht, he.le⟩
  · rintro ⟨t, ht, he⟩
    by_contra hn
    have := h.no hn t ht
    omega

end Objective

section Bounds
variable {R : Type} [Fintype R] (a : R → ℕ) (w : R → ℤ)

theorem weight_mass (v : R) : a v + (w v).natAbs ≤ mass a w :=
  single_le_sum (f := fun u => a u + (w u).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)

/-- The budget used by the original unary reduction already suffices. -/
theorem scale_lower (hr : 0 < Fintype.card R) : mass a w + 2 ≤ scale a w := by
  have h : 2 * (mass a w + 1) ≤ 16 * Fintype.card R * (mass a w + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)
  unfold scale
  omega

end Bounds

section Reduction

variable {n s : ℕ} (m : NMTSInstance n) (f : Leg n → Fin s)

def legVertexMass (s : ℕ) (v : V s (Leg n)) : ℤ := m.bases s v

def legEdgeMass : Finset (V s (Leg n)) → ℤ :=
  signedEdge (m.query f) (legVertexMass m s) (m.steps s)

/-- Only internal joins are compared to the gadget charge: a singleton need
not agree with `m.additive`. -/
theorem signedCharge_join (l r : JoinTree (V s (Leg n)))
    (ht : On (m.query f) (l.leafSet ∪ r.leafSet) (.join l r)) :
    signedCharge (m.query f) (legVertexMass m s) (legEdgeMass m f) (l.leafSet ∪ r.leafSet) =
      (m.additive s (l.leafSet ∪ r.leafSet) : ℤ) := by
  obtain ⟨z, hz, htop, hcharge⟩ := support_charge m.X m.Y m.D m.portPenalty f
    (fun e => by have := m.penalty_pos e; omega) l r ht
  have o := legOrientation (p := m.query f) (f := f) rfl
  rw [legEdgeMass, o.signedCharge_at (legVertexMass m s) (m.steps s) hz htop]
  rw [htop] at hcharge
  exact hcharge.symm

theorem signedCost_eq_addCost (t : JoinTree (V s (Leg n))) (ht : IsValidPlan (m.query f) t) :
    signedCost (m.query f) (legVertexMass m s) (legEdgeMass m f) t =
      (addCost (m.additive s) t : ℤ) := by
  have ho : On (m.query f) t.leafSet t := ⟨rfl, ht.1.1, ht.2⟩
  clear ht
  induction t with
  | leaf => simp [signedCost, addCost]
  | join l r ihl ihr =>
    rw [JoinTree.leafSet_join] at ho
    obtain ⟨hl, hr, _⟩ := joinChildren ho
    rw [signedCost, signedCharge_join m f l r ho, ihl hl, ihr hr, addCost,
      Nat.cast_add, Nat.cast_add]

/-- The unary bound for the multiplicative encoding also bounds the unscaled
local mass, since `scale` dominates the sum of all local masses. -/
private theorem local_mass_bound {R : Type} [Fintype R] [DecidableEq R]
    {a : R → ℕ} {w : R → ℤ} {D N : ℕ} (h : UnaryBounds a w D N) (v : R) :
    a v + (w v).natAbs ≤ N := by
  have hr : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨v⟩
  have hscale := scale_lower a w hr
  calc
    a v + (w v).natAbs ≤ mass a w := weight_mass a w v
    _ ≤ scale a w := by omega
    _ ≤ baseNat a w v := Nat.le_add_right _ _
    _ ≤ N := (h.base v).2

variable (u : ThreePartitionInstance)

/-- The 3-Partition reduction works for any attachment map in the indicated
port range. `unaryBound k B` is the explicit polynomial of the original reduction. -/
theorem signed_reduction (f : Leg u.n → Fin s) (hs : 0 < s) (hsn : s ≤ u.n ^ 2) :
    let m := toNMTS u
    SignedReduction u.Has3Partition (m.query f) (legVertexMass m s) (legEdgeMass m f)
      (m.additiveTarget s) (unaryBound u.k u.B) := by
  intro m
  have h : UnaryBounds (m.bases s) (m.steps s) (m.offset s) (unaryBound u.k u.B) :=
    m.unary_bounds hs hsn
  refine ⟨h.vertices, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [legVertexMass, Int.natAbs_natCast]
    exact (Nat.le_add_right _ _).trans (local_mass_bound h v)
  · have o := legOrientation (p := m.query f) (f := f) rfl
    have pair {x y} (he : (m.query f).Adj x y) :
        (legEdgeMass m f {x, y}).natAbs ≤ unaryBound u.k u.B := by
      rw [legEdgeMass, o.signedEdge_pair _ _ he]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [legVertexMass, Int.natAbs_natCast, Nat.add_comm]
      exact local_mass_bound h y
    intro e he
    obtain ⟨x, y, _, hxy | hyx, rfl⟩ := mem_queryEdges.mp he
    · exact pair hxy
    · rw [pair_comm]; exact pair hyx
  · have ht : m.additiveTarget s ≤ m.offset s := Nat.le_add_left _ _
    have := h.accuracy
    omega
  · intro t ht
    rw [signedCost_eq_addCost m f t ht]
    exact_mod_cast (m.additive_lower f hs t ht).1
  · intro hy
    obtain ⟨t, ht, he⟩ := m.additive_yes f hs ((flow_iff u).mp hy)
    exact ⟨t, ht, by rw [signedCost_eq_addCost m f t ht, he]⟩
  · intro hn t ht
    rw [signedCost_eq_addCost m f t ht]
    exact_mod_cast m.additive_no f hs (mt (flow_iff u).mpr hn) t ht

/-- Strong unit gap on `S_{n²}` via `spiderIso`, with `n = kB`. -/
theorem spider_signed_reduction :
    let m := toNMTS u
    SignedReduction u.Has3Partition (spiderProblem u) (legVertexMass m 1)
      (legEdgeMass m (fun _ => 0)) (m.additiveTarget 1) (unaryBound u.k u.B) := by
  have hn := (toNMTS u).hn
  exact signed_reduction u (fun _ => 0) (by decide) (by nlinarith)

/-- Strong unit gap on `D_{n²}` via `subcubicIso`, with `n = kB`. -/
theorem subcubic_signed_reduction :
    let m := toNMTS u
    SignedReduction u.Has3Partition (subcubicSpiderProblem u) (legVertexMass m (u.n ^ 2))
      (legEdgeMass m (portIndex u.n)) (m.additiveTarget (u.n ^ 2)) (unaryBound u.k u.B) := by
  have hn := (toNMTS u).hn
  exact signed_reduction u (portIndex u.n) (by positivity) le_rfl

end Reduction

end

end JoinOrder.TreeClsHard

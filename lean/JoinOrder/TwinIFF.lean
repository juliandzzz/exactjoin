import JoinOrder.WeightedTwin
import JoinOrder.LeafQuotient

/-!
# Structural twins and universal factorized exactness

Run the weighted-twin recurrence on the problem with orbit-minimum charges.
The matching test is precisely when this relaxation is exact for every
nonnegative factorization. Edges here are unordered two-element supports,
as in `QueryGraph.queryEdges`.
-/

namespace JoinOrder.TwinIFF

open Finset QueryGraph WeightedTwin

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} {c : V → Fin r} {i : Fin r}

/-- Pairwise structural twinning. Classes need not be maximal or nonempty. -/
def Twins (G : SimpleGraph V) (c : V → Fin r) : Prop :=
  ∀ ⦃x y z⦄, c x = c y → x ≠ z → y ≠ z → (G.Adj x z ↔ G.Adj y z)

def fiber (c : V → Fin r) (i : Fin r) : Finset V := univ.filter (fun v => c v = i)

omit [DecidableEq V] in
@[simp] theorem mem_fiber {x : V} : x ∈ fiber c i ↔ c x = i := by simp [fiber]

def incEdges (G : SimpleGraph V) (H : Finset V) : Finset (Finset V) := by
  classical exact univ.filter fun e => ∃ x ∈ H, ∃ y, G.Adj x y ∧ e = {x, y}

def hasDisjointIncEdges (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∃ e ∈ incEdges G H, ∃ f ∈ incEdges G H, Disjoint e f

def Safe (G : SimpleGraph V) (c : V → Fin r) : Prop :=
  ∀ i, ¬ hasDisjointIncEdges G (fiber c i)

theorem mem_incEdges {e H : Finset V} :
    e ∈ incEdges G H ↔ ∃ x ∈ H, ∃ y, G.Adj x y ∧ e = {x, y} := by
  classical simp [incEdges]

structure Square (G : SimpleGraph V) (x y u v : V) : Prop where
  xy : x ≠ y
  xu : G.Adj x u
  uy : G.Adj u y
  yv : G.Adj y v
  vx : G.Adj v x
  uv : u ≠ v

omit [Fintype V] [DecidableEq V] in
private theorem transfer (ht : Twins G c) {a b x y : V} (ha : c a = c x)
    (hb : c b = c y) (hne : x ≠ y) (hab : G.Adj a b) : G.Adj x y := by
  by_cases hxb : x = b
  · subst x
    exact ((ht (ha.trans hb) hab.ne hne.symm).mp hab).symm
  exact ((ht hb (Ne.symm hxb) hne.symm).mp ((ht ha hab.ne hxb).mp hab).symm).symm

theorem matching_square (ht : Twins G c) (h : hasDisjointIncEdges G (fiber c i)) :
    ∃ x ∈ fiber c i, ∃ y ∈ fiber c i, ∃ u v, Square G x y u v := by
  obtain ⟨e, he, f, hf, hd⟩ := h
  obtain ⟨x, hx, u, hu, rfl⟩ := mem_incEdges.mp he
  obtain ⟨y, hy, v, hv, rfl⟩ := mem_incEdges.mp hf
  simp only [disjoint_insert_left, mem_insert, mem_singleton, disjoint_singleton_left,
    not_or] at hd
  have hxy := (mem_fiber.mp hx).trans (mem_fiber.mp hy).symm
  exact ⟨x, hx, y, hy, u, v, hd.1.1, hu, ((ht hxy hu.ne (Ne.symm hd.2.1)).mp hu).symm,
    hv, ((ht hxy.symm hv.ne hd.1.2).mp hv).symm, hd.2.2⟩

private theorem overlap (hs : ¬ hasDisjointIncEdges G (fiber c i)) {x y u v : V}
    (hx : c x = i) (hy : c y = i) (hu : G.Adj x u) (hv : G.Adj y v)
    (hxy : x ≠ y) (hxv : x ≠ v) (huy : u ≠ y) : u = v := by
  by_contra huv
  exact hs ⟨_, mem_incEdges.mpr ⟨x, mem_fiber.mpr hx, u, hu, rfl⟩, _,
    mem_incEdges.mpr ⟨y, mem_fiber.mpr hy, v, hv, rfl⟩, by simp [hxy.symm, hxv.symm, huy.symm, Ne.symm huv]⟩

omit [DecidableEq V] in
private theorem frontier (hg : G.Connected) {S : Finset V} (hne : S.Nonempty)
    (h : S ≠ univ) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  obtain ⟨a, ha⟩ := hne
  by_contra! hno
  apply h
  apply eq_univ_of_forall
  intro b
  have hr := (SimpleGraph.reachable_iff_reflTransGen a b).mp (hg.preconnected a b)
  induction hr with
  | refl => exact ha
  | @tail x y _ hxy ih => exact by_contradiction fun h => hno x ih y h hxy

/-- The non-isolated alternatives distinguish independent bundles from
pendant triangles. Only the anchor, not its incident bundle, must be unique. -/
def Pendant (G : SimpleGraph V) (c : V → Fin r) (i : Fin r) (u : V) : Prop :=
  c u ≠ i ∧ fiber c (c u) = {u} ∧
  (∀ x ∈ fiber c i, ∀ z, c z ≠ i → (G.Adj x z ↔ z = u)) ∧
  ((∀ x ∈ fiber c i, ∀ y ∈ fiber c i, ¬ G.Adj x y) ∨
    ∃ x y, fiber c i = {x, y} ∧ G.Adj x y)

theorem classify (hg : G.Connected) (ht : Twins G c) (hn : 2 ≤ (fiber c i).card)
    (hs : ¬ hasDisjointIncEdges G (fiber c i)) :
    (fiber c i = univ ∧ ((fiber c i).card = 2 ∨ (fiber c i).card = 3) ∧
      ∀ x y, x ≠ y → G.Adj x y) ∨ ∃! u, Pendant G c i u := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hn
  have ca := mem_fiber.mp ha
  have cb := mem_fiber.mp hb
  by_cases hall : fiber c i = univ
  · left
    have hi (x : V) : c x = i := mem_fiber.mp (hall.symm ▸ mem_univ x)
    obtain ⟨p, _, q, _, hpq⟩ := frontier hg (singleton_nonempty a)
      (fun hh => hab (mem_singleton.mp (hh.symm ▸ mem_univ b)).symm)
    have clique (x y : V) (hne : x ≠ y) : G.Adj x y :=
      transfer ht ((hi p).trans (hi x).symm) ((hi q).trans (hi y).symm) hne hpq
    refine ⟨hall, ?_, clique⟩
    by_cases h : fiber c i ⊆ {a, b}
    · have := (card_le_card h).trans card_le_two
      omega
    obtain ⟨d, _, hd⟩ := not_subset.mp h
    simp only [mem_insert, mem_singleton, not_or] at hd
    have hsub : fiber c i ⊆ {a, b, d} := by
      intro w hw
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact h.2.1 ((overlap hs ca (hi d) (clique a b hab) (clique d w (Ne.symm h.2.2))
        (Ne.symm hd.1) (Ne.symm h.1) (Ne.symm hd.2)).symm)
    have := (card_le_card hsub).trans card_le_three
    omega
  right
  obtain ⟨x, hx, u, hu, hxu⟩ := frontier hg ⟨a, ha⟩ hall
  have cu : c u ≠ i := fun h => hu (mem_fiber.mpr h)
  have ne {z : V} (hz : z ∈ fiber c i) : z ≠ u := fun h => hu (h ▸ hz)
  have adj (z : V) (hz : z ∈ fiber c i) : G.Adj z u :=
    (ht ((mem_fiber.mp hx).trans (mem_fiber.mp hz).symm) hxu.ne (ne hz)).mp hxu
  have unique (z : V) (hz : z ∈ fiber c i) (w : V) (hw : c w ≠ i) :
      G.Adj z w ↔ w = u := by
    refine ⟨fun h => ?_, fun h => h.symm ▸ adj z hz⟩
    have haw : a ≠ w := fun e => hw (e ▸ ca)
    exact overlap hs cb ca ((ht ((mem_fiber.mp hz).trans cb.symm) h.ne
      (fun e => hw (e ▸ cb))).mp h) (adj a ha) hab.symm (ne hb) haw.symm
  refine ⟨u, ⟨cu, ?_, unique, ?_⟩, fun w hw => ((hw.2.2.1 a ha u cu).mp (adj a ha)).symm⟩
  · ext w
    simp only [mem_fiber, mem_singleton]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hw : c w ≠ i := h.symm ▸ cu
    exact (unique a ha w hw).mp ((ht h (fun e => hw (e ▸ ca)) (ne ha).symm).mpr
      (adj a ha).symm).symm
  · by_cases h : ∀ z ∈ fiber c i, ∀ w ∈ fiber c i, ¬ G.Adj z w
    · exact Or.inl h
    push Not at h
    obtain ⟨z, hz, w, hw, hzw⟩ := h
    right
    refine ⟨z, w, Subset.antisymm ?_ (insert_subset hz (singleton_subset_iff.mpr hw)), hzw⟩
    intro d hd
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact ne hw (overlap hs (mem_fiber.mp hz) (mem_fiber.mp hd) hzw (adj d hd)
      (Ne.symm h.1) (ne hz) (Ne.symm h.2))

/-! ## The orbit relaxation is a genuine `WeightedTwin.D` instance -/

def skeleton (G : SimpleGraph V) (charge : Finset V → Rat) : Problem V :=
  ⟨G.Adj, charge⟩

@[simp] theorem graph_skeleton (G : SimpleGraph V) (w : Finset V → Rat) :
    queryGraph (skeleton G w) = G := by
  apply SimpleGraph.ext
  funext x y
  exact propext ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

def orbit (c : V → Fin r) (k : Fin r → ℕ) : Finset (Finset V) :=
  univ.filter (fun S => countVec c S = k)

def price (c : V → Fin r) (w : Finset V → Rat) (k : Fin r → ℕ) : Rat :=
  if h : (orbit c k).Nonempty then ((orbit c k).image w).min' (h.image w) else 0

omit [DecidableEq V] in
theorem price_le (c : V → Fin r) (w : Finset V → Rat) (S : Finset V) :
    price c w (countVec c S) ≤ w S := by
  have h : S ∈ orbit c (countVec c S) := by simp [orbit]
  rw [price, dite_eq_left ⟨S, h⟩]
  exact min'_le _ _ (mem_image_of_mem w h)

omit [DecidableEq V] in
theorem price_attained (c : V → Fin r) (w : Finset V → Rat) (S : Finset V) :
    ∃ T, countVec c T = countVec c S ∧ w T = price c w (countVec c S) := by
  have h : (orbit c (countVec c S)).Nonempty := ⟨S, by simp [orbit]⟩
  rw [price, dite_eq_left h]
  obtain ⟨T, ht, he⟩ := mem_image.mp (min'_mem _ (h.image w))
  exact ⟨T, (mem_filter.mp ht).2, he⟩

private def link (G : SimpleGraph V) (c : V → Fin r) (i j : Fin r) : Prop :=
  ∃ x y, c x = i ∧ c y = j ∧ G.Adj x y

def relaxed (G : SimpleGraph V) (c : V → Fin r) (w : Finset V → Rat) : Problem V :=
  skeleton G (fun S => price c w (countVec c S))

def layout (ht : Twins G c) (w : Finset V → Rat) : Layout (relaxed G c w) r := by
  classical
  refine { cls := c
           graph := { Adj := fun i j => i ≠ j ∧ link G c i j
                      symm := ?_
                      loopless := ⟨fun _ h => h.1 rfl⟩ }
           isTrueTwin := fun i => decide (link G c i i)
           charge := price c w
           adj_iff := ?_
           card_eq := fun _ => rfl }
  · exact ⟨fun _ _ ⟨hne, x, y, hx, hy, h⟩ => ⟨hne.symm, y, x, hy, hx, h.symm⟩⟩
  · intro x y hxy
    change G.Adj x y ∨ G.Adj y x ↔
      (c x ≠ c y ∧ link G c (c x) (c y)) ∨ c x = c y ∧ decide (link G c (c x) (c x)) = true
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hl : link G c (c x) (c y) := ⟨x, y, rfl, rfl, h.elim id SimpleGraph.Adj.symm⟩
      by_cases he : c x = c y
      · exact Or.inr ⟨he, he.symm ▸ hl⟩
      exact Or.inl ⟨he, hl⟩
    · intro h
      have hl : link G c (c x) (c y) := h.elim And.right (fun h => by rw [← h.1]; exact h.2)
      obtain ⟨a, b, ha, hb, e⟩ := hl
      exact Or.inl (transfer ht ha hb hxy e)

def quotient (ht : Twins G c) (w : Finset V → Rat) : Rat :=
  D (layout ht w) (countVec c univ)

theorem quotient_lower (ht : Twins G c) (w : Finset V → Rat) (t : JoinTree V)
    (hv : IsValidPlan (skeleton G w) t) : quotient ht w ≤ COut (skeleton G w) t := by
  have h : On (relaxed G c w) univ t := on_univ_iff_valid.mpr ⟨hv.1, by
    have hn := hv.2
    clear hv
    induction t with
    | leaf => trivial
    | join l r il ir => exact ⟨hn.1, il hn.2.1, ir hn.2.2⟩⟩
  apply (lower (layout ht w) univ t h).trans
  clear hv h
  induction t with
  | leaf => exact le_rfl
  | join l r il ir =>
    rw [COut_join, COut_join]
    exact add_le_add (add_le_add (price_le c w _) il) ir

/-- Factorization on *all* induced edges, including chords and true twin edges. -/
def edges (G : SimpleGraph V) := queryEdges (skeleton G (fun _ => 0))

theorem mem_edges {e : Finset V} : e ∈ edges G ↔ ∃ x y, G.Adj x y ∧ e = {x, y} := by
  rw [edges, mem_queryEdges]
  exact ⟨fun ⟨x, y, _, h, e⟩ => ⟨x, y, h.elim id SimpleGraph.Adj.symm, e⟩,
    fun ⟨x, y, h, e⟩ => ⟨x, y, h.ne, Or.inl h, e⟩⟩

structure Weights (G : SimpleGraph V) where
  base : V → Rat
  factor : Finset V → Rat
  floor : Rat
  hb : ∀ x, 0 ≤ base x
  hf : ∀ e ∈ edges G, 0 ≤ factor e
  hF : 0 ≤ floor

variable (p : Weights G)

def raw (S : Finset V) : Rat :=
  (∏ x ∈ S, p.base x) * ∏ e ∈ edgesIn (edges G) S, p.factor e

def charge (S : Finset V) : Rat := max p.floor (raw p S)

def physical : Problem V := skeleton G (charge p)

theorem raw_nonneg (S : Finset V) : 0 ≤ raw p S :=
  mul_nonneg (prod_nonneg fun x _ => p.hb x)
    (prod_nonneg fun e h => p.hf e (mem_filter.mp h).1)

theorem charge_nonneg (S : Finset V) : 0 ≤ (physical p).card S :=
  p.hF.trans (le_max_left _ _)

/-! ## Exchange inside a proper nontrivial fiber -/

/-- The order key is fixed before lifting; no division by a vertex or edge
weight is needed. The fallback is never used at an exchange. -/
def key (c : V → Fin r) (x : V) : Rat := by
  classical
  exact if h : ∃ u, c u ≠ c x ∧ G.Adj x u then
    p.base x * p.factor {x, h.choose} else 0

private theorem raw_insert {x u : V} {S : Finset V} (hx : x ∉ S) (hu : u ∈ S)
    (ha : ∀ z ∈ S, G.Adj x z ↔ z = u) :
    raw p (insert x S) = (p.base x * p.factor {x, u}) * raw p S := by
  have hno : ({x, u} : Finset V) ∉ edgesIn (edges G) S :=
    fun h => hx ((mem_filter.mp h).2 (by simp))
  have he : edgesIn (edges G) (insert x S) = insert {x, u} (edgesIn (edges G) S) := by
    ext e
    constructor
    · intro h
      obtain ⟨he, hsub⟩ := mem_filter.mp h
      obtain ⟨a, b, hab, rfl⟩ := mem_edges.mp he
      have h1 := mem_insert.mp (hsub (show a ∈ ({a, b} : Finset V) by simp))
      have h2 := mem_insert.mp (hsub (show b ∈ ({a, b} : Finset V) by simp))
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · exact (hab.ne rfl).elim
      · exact mem_insert.mpr (.inl (by rw [(ha b h2).mp hab]))
      · exact mem_insert.mpr (.inl (by rw [(ha a h1).mp hab.symm, pair_comm]))
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨he,
          insert_subset h1 (singleton_subset_iff.mpr h2)⟩))
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact mem_filter.mpr ⟨mem_edges.mpr ⟨x, u, (ha u hu).mpr rfl, rfl⟩,
          insert_subset_insert x (singleton_subset_iff.mpr hu)⟩
      exact edgesIn_mono (subset_insert _ _) h
  rw [raw, he, prod_insert hno, prod_insert hx, raw, mul_mul_mul_comm]

omit [Fintype V] [DecidableEq V] in
private theorem neighbor {S : Finset V} (hc : (G.induce (↑S : Set V)).Connected)
    (hn : 1 < S.card) {x : V} (hx : x ∈ S) : ∃ y ∈ S, G.Adj x y := by
  have : Nontrivial (↑S : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp hn)
  obtain ⟨y, hy⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr
    (hc.preconnected.not_isIsolated ⟨x, hx⟩)
  exact ⟨y, y.property, hy⟩

/-- A missing same-class mate is the only situation where an exchange is
needed. In a pendant triangle this rules out the internal edge: if both twins
are present (including an anchor-free cherry), the entire fiber is fixed. -/
private theorem raw_key (hg : G.Connected) (ht : Twins G c) (hs : Safe G c)
    (hn : 4 ≤ Fintype.card V) {S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : x ≠ y) (he : c y = c x) (hS : 1 < (insert x S).card)
    (hc : (G.induce (↑(insert x S) : Set V)).Connected) :
    raw p (insert x S) = key p c x * raw p S := by
  classical
  have hxH : x ∈ fiber c (c x) := mem_fiber.mpr rfl
  have hyH := mem_fiber.mpr he
  rcases classify hg ht (one_lt_card.mpr ⟨x, hxH, y, hyH, hxy⟩) (hs _) with h | h
  · rw [h.1, card_univ] at h
    omega
  obtain ⟨u, ⟨hu, _, hlink, hshape⟩, _⟩ := h
  have out (z : V) (hz : z ∈ S) (ha : G.Adj x z) : c z ≠ c x := by
    intro h
    rcases hshape with hf | ⟨a, b, heq, _⟩
    · exact hf x hxH z (mem_fiber.mpr h) ha
    have hsub : ({x, y, z} : Finset V) ⊆ fiber c (c x) :=
      insert_subset hxH (insert_subset hyH (singleton_subset_iff.mpr (mem_fiber.mpr h)))
    have hcard := card_le_card hsub
    rw [heq] at hcard
    have hyz : y ≠ z := fun e => hy (e.symm ▸ hz)
    simp [hxy, ha.ne, hyz] at hcard
    have := @card_le_two V _ a b
    omega
  have link (z : V) (hz : z ∈ S) : G.Adj x z ↔ z = u := by
    refine ⟨fun h => (hlink x hxH z (out z hz h)).mp h, ?_⟩
    rintro rfl
    exact (hlink x hxH z hu).mpr rfl
  obtain ⟨z, hz, e⟩ := neighbor hc hS (mem_insert_self _ _)
  have hzS := (mem_insert.mp hz).resolve_left e.ne'
  have huS : u ∈ S := (link z hzS).mp e ▸ hzS
  have hex : ∃ v, c v ≠ c x ∧ G.Adj x v := ⟨u, hu, (link u huS).mpr rfl⟩
  have eq := (hlink x hxH hex.choose hex.choose_spec.1).mp hex.choose_spec.2
  rw [raw_insert p hx huS link, key, dite_eq_left hex, eq]

private theorem connected_layout (ht : Twins G c) (w : Finset V → Rat) (S : Finset V) :
    (G.induce (↑S : Set V)).Connected ↔ Connected (layout ht w) (countVec c S) := by
  have h := connected_iff (layout ht w) S
  rw [show queryGraph (relaxed G c w) = G from graph_skeleton G _] at h
  exact h

private theorem conn_count (ht : Twins G c) {S T : Finset V} (he : countVec c S = countVec c T)
    (hc : (G.induce (↑S : Set V)).Connected) : (G.induce (↑T : Set V)).Connected := by
  have hh := connected_layout ht (fun _ => 0)
  exact (hh T).mpr (he ▸ (hh S).mp hc)

omit [Fintype V] [DecidableEq V] in
private theorem card_count {S T : Finset V} (he : countVec c S = countVec c T) : S.card = T.card :=
  by simpa using congrArg total he

omit [Fintype V] in
private theorem replace_count {S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    (he : c x = c y) : countVec c (insert x S) = countVec c (insert y S) := by
  funext j
  by_cases h : c y = j <;> simp [countVec, filter_insert, he, h, hx, hy]

/-! ## Fixed tie-safe prefixes -/

private def order (q : V → Rat) (c : V → Fin r) (i : Fin r) :=
  (fiber c i).toList.mergeSort (fun x y => decide (q x ≤ q y))

def pick (q : V → Rat) (c : V → Fin r) (k : Fin r → ℕ) :=
  univ.filter fun x => x ∈ (order q c (c x)).take (k (c x))

private theorem pick_fiber (q : V → Rat) (c : V → Fin r) (k : Fin r → ℕ) (i : Fin r) :
    (pick q c k).filter (fun x => c x = i) = ((order q c i).take (k i)).toFinset := by
  ext x
  simp only [pick, mem_filter, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨h, rfl⟩; exact h
  · intro h
    have hi : c x = i := by
      simpa [order] using (List.take_sublist (k i) (order q c i)).subset h
    exact ⟨by rw [hi]; exact h, hi⟩

/-- The selected multipliers coincide with the leaf quotient inventory,
including multiplicity when several vertices have the same weight. -/
theorem prefix_inventory (q : V → Rat) (c : V → Fin r) (k : Fin r → ℕ) (i : Fin r) :
    (∏ x ∈ (pick q c k).filter (fun x => c x = i), q x) =
      LeafQuotient.prefixProduct q (fiber c i) (k i) := by
  rw [pick_fiber]
  exact prod_sorted_prefix q (fiber c i) (k i)

private theorem pick_count (q : V → Rat) (c : V → Fin r) (S : Finset V) :
    countVec c (pick q c (countVec c S)) = countVec c S := by
  funext i
  have h : (order q c i).Nodup := List.nodup_mergeSort.mpr (nodup_toList _)
  have hle : countVec c S i ≤ (fiber c i).card := card_le_card (filter_subset_filter _ (subset_univ S))
  rw [countVec, pick_fiber, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup h),
    List.length_take, order, List.length_mergeSort, length_toList, min_eq_left hle]

private theorem pick_mono (q : V → Rat) (c : V → Fin r) {k l : Fin r → ℕ} (h : k ≤ l) :
    pick q c k ⊆ pick q c l := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (List.take_sublist_take_left (h (c x))).subset
    (mem_filter.mp hx).2⟩

private theorem pick_le {q : V → Rat} {k : Fin r → ℕ} {x y : V} (he : c y = c x)
    (hx : x ∈ pick q c k) (hy : y ∉ pick q c k) : q x ≤ q y := by
  let l := order q c (c x)
  let n := k (c x)
  have h1 : x ∈ l.take n := (mem_filter.mp hx).2
  have h2 : y ∉ l.take n := fun h => hy (mem_filter.mpr ⟨mem_univ _, by rw [he]; exact h⟩)
  have h3 : y ∈ l.take n ++ l.drop n := by simp [l, order, he]
  have hsorted : (l.take n ++ l.drop n).Pairwise (fun a b => decide (q a ≤ q b) = true) := by
    rw [List.take_append_drop]
    exact List.pairwise_mergeSort (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans
      (of_decide_eq_true b))) (fun a b => by simp [le_total]) _
  exact of_decide_eq_true ((List.pairwise_append.mp hsorted).2.2 x h1 y
    ((List.mem_append.mp h3).resolve_left h2))

/-- Swap one missing prefix member for one excess member in its fiber.
The common remainder keeps all other factors, even at shared anchors. -/
private theorem pick_raw_le (hg : G.Connected) (ht : Twins G c) (hs : Safe G c)
    (hn : 4 ≤ Fintype.card V) {k : Fin r → ℕ} {T : Finset V}
    (hT : 1 < T.card) (hc : (G.induce (↑T : Set V)).Connected) (he : countVec c T = k) :
    raw p (pick (key p c) c k) ≤ raw p T := by
  let S := pick (key p c) c k
  have eq : countVec c S = countVec c T := by unfold S; rw [← he]; exact pick_count _ _ _
  by_cases h : S ⊆ T
  · exact le_of_eq (congrArg (raw p) (eq_of_subset_of_card_le h (card_count eq).symm.le))
  obtain ⟨x, hx, hxt⟩ := not_subset.mp h
  have hnone : ¬ T.filter (fun y => c y = c x) ⊆ S.filter (fun y => c y = c x) := by
    intro hsub
    have hcard := congrFun eq (c x)
    have hh := eq_of_subset_of_card_le hsub (le_of_eq hcard)
    exact hxt (mem_filter.mp (hh.symm ▸ mem_filter.mpr ⟨hx, rfl⟩ : x ∈ T.filter (fun y => c y = c x))).1
  obtain ⟨y, hy, hys⟩ := not_subset.mp hnone
  obtain ⟨hyt, hyx⟩ := mem_filter.mp hy
  have hyS : y ∉ S := fun h => hys (mem_filter.mpr ⟨h, hyx⟩)
  let R := T.erase y
  have hxR : x ∉ R := fun h => hxt (mem_erase.mp h).2
  have hyR : y ∉ R := notMem_erase _ _
  have hxy : x ≠ y := fun e => hxt (e.symm ▸ hyt)
  have hu : insert y R = T := insert_erase hyt
  have heq : countVec c (insert x R) = countVec c T :=
    (replace_count hxR hyR hyx.symm).trans (congrArg (countVec c) hu)
  have ht' := conn_count ht heq.symm hc
  have hn' : 1 < (insert x R).card := by rw [card_count heq]; exact hT
  refine (pick_raw_le hg ht hs hn hn' ht' (heq.trans he)).trans ?_
  rw [raw_key p hg ht hs hn hxR hyR hxy hyx hn' ht', ← hu,
    raw_key p hg ht hs hn hyR hxR hxy.symm hyx.symm (by rw [hu]; exact hT) (by rw [hu]; exact hc)]
  exact mul_le_mul_of_nonneg_right (pick_le hyx hx hyS) (raw_nonneg p _)
termination_by (pick (key p c) c k \ T).card
decreasing_by
  apply card_lt_card
  refine ⟨?_, fun bad => (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨hx, hxt⟩))).2 (mem_insert_self _ _)⟩
  intro z hz
  obtain ⟨hz, nz⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨hz, fun zt => nz (mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => hyS (e ▸ hz), zt⟩))⟩

/-! ## Lifting disjoint splits -/

private def Canon (c : V → Fin r) (S : Finset V) : Prop :=
  1 < S.card → charge p S = price c (charge p) (countVec c S) ∧
    (4 ≤ Fintype.card V → S = pick (key p c) c (countVec c S))

private theorem canon_full (c : V → Fin r) : Canon p c univ := by
  have full (S : Finset V) (he : countVec c S = countVec c univ) : S = univ :=
    eq_of_subset_of_card_le (subset_univ _) (card_count he).symm.le
  obtain ⟨T, ht, h⟩ := price_attained c (charge p) univ
  rw [full T ht] at h
  exact fun _ => ⟨h, fun _ => (full _ (pick_count _ _ _)).symm⟩

private theorem canon_sub (hg : G.Connected) (ht : Twins G c) (hs : Safe G c)
    {S T : Finset V} (hS : Canon p c S) (hsub : T ⊂ S)
    (hc : (G.induce (↑T : Set V)).Connected) :
    ∃ U ⊆ S, countVec c U = countVec c T ∧ Canon p c U := by
  by_cases hn : 1 < T.card
  · obtain ⟨R, he, hr⟩ := price_attained c (charge p) T
    have hlt := card_lt_card hsub
    by_cases h : 4 ≤ Fintype.card V
    · have hle : countVec c T ≤ countVec c S := fun _ => card_le_card (filter_subset_filter _ hsub.1)
      have hp := pick_mono (key p c) c hle
      rw [← (hS (by omega)).2 h] at hp
      refine ⟨_, hp, pick_count _ _ _, fun _ => ?_⟩
      rw [pick_count]
      have hb := price_le c (charge p) (pick (key p c) c (countVec c T))
      rw [pick_count] at hb
      refine ⟨le_antisymm ?_ hb, fun _ => rfl⟩
      rw [← hr]
      exact max_le_max le_rfl (pick_raw_le p hg ht hs h (by rw [card_count he]; exact hn)
        (conn_count ht he.symm hc) he)
    · -- In particular, if the sole class is K₃, take its cheapest pair.
      have hf : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
      exact ⟨R, by rw [hf]; exact subset_univ _, he, fun _ => ⟨by rw [he]; exact hr,
        fun h4 => (h h4).elim⟩⟩
  exact ⟨T, hsub.1, rfl, fun h => (hn h).elim⟩

/-- Two non-leaf siblings cannot compete for even one class. -/
theorem sibling_separation (hs : Safe G c) {L R : Finset V} (hd : Disjoint L R)
    (hl : (G.induce (↑L : Set V)).Connected) (hr : (G.induce (↑R : Set V)).Connected)
    (hnl : 1 < L.card) (hnr : 1 < R.card) {x y : V} (hx : x ∈ L) (hy : y ∈ R) : c x ≠ c y := by
  intro he
  obtain ⟨u, hu, hxu⟩ := neighbor hl hnl hx
  obtain ⟨v, hv, hyv⟩ := neighbor hr hnr hy
  apply hs (c y)
  exact ⟨_, mem_incEdges.mpr ⟨x, mem_fiber.mpr he, u, hxu, rfl⟩, _,
    mem_incEdges.mpr ⟨y, mem_fiber.mpr rfl, v, hyv, rfl⟩,
    hd.mono (insert_subset hx (singleton_subset_iff.mpr hu))
      (insert_subset hy (singleton_subset_iff.mpr hv))⟩

omit [Fintype V] in
private theorem complement_count {S U : Finset V} {a b : Fin r → ℕ} (h : U ⊆ S)
    (he : countVec c U = a) (hs : a + b = countVec c S) : countVec c (S \ U) = b := by
  apply add_left_cancel (a := a)
  rw [hs, ← he, ← countVec_union c disjoint_sdiff, union_sdiff_of_subset h]

/-- Canonical non-leaf children are disjoint by separation. A singleton
sibling instead takes the unused identity, since leaves pay nothing. -/
private theorem canon_split (hg : G.Connected) (ht : Twins G c) (hs : Safe G c)
    {S L R : Finset V} (hS : Canon p c S) (hu : L ∪ R = S) (hd : Disjoint L R)
    (hl : (G.induce (↑L : Set V)).Connected) (hr : (G.induce (↑R : Set V)).Connected)
    (nl : 0 < L.card) (nr : 0 < R.card) :
    ∃ A B, A ∪ B = S ∧ Disjoint A B ∧ countVec c A = countVec c L ∧
      countVec c B = countVec c R ∧ Canon p c A ∧ Canon p c B := by
  have nc : S.card = L.card + R.card := hu ▸ card_union_of_disjoint hd
  have ec : countVec c L + countVec c R = countVec c S := by rw [← hu, countVec_union c hd]
  obtain ⟨A, hA, ea, ca⟩ := canon_sub p hg ht hs hS
    ⟨hu ▸ subset_union_left, fun e => by have := card_le_card e; omega⟩ hl
  obtain ⟨B, hB, eb, cb⟩ := canon_sub p hg ht hs hS
    ⟨hu ▸ subset_union_right, fun e => by have := card_le_card e; omega⟩ hr
  by_cases hn : 1 < L.card
  · by_cases hm : 1 < R.card
    · have dis : Disjoint A B := by
        apply disjoint_left.mpr
        intro x hx hy
        have h1 : 0 < countVec c L (c x) := ea ▸ countVec_pos.mpr ⟨x, hx, rfl⟩
        have h2 : 0 < countVec c R (c x) := eb ▸ countVec_pos.mpr ⟨x, hy, rfl⟩
        obtain ⟨y, hy, ey⟩ := countVec_pos.mp h1
        obtain ⟨z, hz, ez⟩ := countVec_pos.mp h2
        exact sibling_separation hs hd hl hr hn hm hy hz (ey.trans ez.symm)
      refine ⟨A, B, eq_of_subset_of_card_le (union_subset hA hB) ?_, dis, ea, eb, ca, cb⟩
      rw [card_union_of_disjoint dis, nc, card_count ea, card_count eb]
    have e := complement_count hA ea ec
    exact ⟨A, _, union_sdiff_of_subset hA, disjoint_sdiff, ea, e, ca, fun h =>
      (hm (card_count e ▸ h)).elim⟩
  have e := complement_count hB eb ((add_comm _ _).trans ec)
  exact ⟨_, B, (union_comm _ _).trans (union_sdiff_of_subset hB), disjoint_sdiff.symm, e, eb,
    fun h => (hn (card_count e ▸ h)).elim, cb⟩

private theorem on_join {w : Problem V} {A B S : Finset V} {l r : JoinTree V}
    (hu : A ∪ B = S) (hd : Disjoint A B) (hc : HasCrossingEdge w A B)
    (hl : On w A l) (hr : On w B r) : On w S (.join l r) := by
  refine ⟨by rw [JoinTree.leafSet_join, hl.1, hr.1, hu], ?_, ?_⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    refine ⟨hl.2.1, hr.2.1, fun x hx y hy he => ?_⟩
    subst y
    rw [← hl.1, ← hr.1] at hd
    exact disjoint_left.mp hd (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  · exact ⟨by rw [hl.1, hr.1]; exact hc, hl.2.2, hr.2.2⟩

private theorem realize (hg : G.Connected) (ht : Twins G c) (hs : Safe G c)
    {S : Finset V} (hS : Canon p c S) (hc : Connected (layout ht (charge p)) (countVec c S)) :
    ∃ t, On (physical p) S t ∧ COut (physical p) t = D (layout ht (charge p)) (countVec c S) := by
  let d := layout ht (charge p)
  by_cases hone : S.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hone
    exact ⟨.leaf x, ⟨JoinTree.leafSet_leaf x, by simp, trivial⟩, (D_one d (by simp)).symm⟩
  have hpos := hc.total_pos
  rw [total_countVec] at hpos
  have hn : 1 < S.card := by omega
  obtain ⟨a, b, s, hopt⟩ := D_eq_split (splits_nonempty d (S := S) hc hn)
  have es : a + b = countVec c S := s.sum
  obtain ⟨L, R, hu, hd, hL, hR⟩ := lift_split es
  have hl := (connected_layout ht (charge p) L).mpr (by rw [hL]; exact s.left)
  have hr := (connected_layout ht (charge p) R).mpr (by rw [hR]; exact s.right)
  obtain ⟨A, B, hun, hdis, eA, eB, ca, cb⟩ := canon_split p hg ht hs hS hu hd hl hr
    (by simpa only [← hL, total_countVec] using s.left.total_pos)
    (by simpa only [← hR, total_countVec] using s.right.total_pos)
  have ea := eA.trans hL
  have eb := eB.trans hR
  obtain ⟨l, ol, el⟩ := realize hg ht hs ca (by rw [ea]; exact s.left)
  obtain ⟨r, orr, er⟩ := realize hg ht hs cb (by rw [eb]; exact s.right)
  have edge : HasCrossingEdge (relaxed G c (charge p)) A B :=
    (crossing_iff d hdis).mpr (by change Crossing d (countVec c A) (countVec c B)
                                  rw [ea, eb]; exact s.crossing)
  refine ⟨.join l r, on_join hun hdis edge ol orr, ?_⟩
  rw [COut_join, ol.1, orr.1, hun, el, er, ea, eb, add_assoc]
  exact (congrArg (· + (D d a + D d b)) (hS hn).1).trans hopt.symm
termination_by S.card
decreasing_by
  · simpa only [← ea, total_countVec] using (show total a < total (countVec c S) from s.smaller.1)
  · simpa only [← eb, total_countVec] using (show total b < total (countVec c S) from s.smaller.2)

/-- The lower bound is attained by a physical plan, even with zeros or an active floor. -/
theorem exact_of_safe (hg : G.Connected) (ht : Twins G c) (hs : Safe G c) :
    IsOptimumValue (physical p) (quotient ht (charge p)) := by
  have hc : Connected (layout ht (charge p)) (countVec c univ) := by
    rw [← connected_layout, coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hg
  obtain ⟨t, ht', et⟩ := realize p hg ht hs (canon_full p c) hc
  exact ⟨⟨t, on_univ_iff_valid.mp ht', et⟩, quotient_lower ht (charge p)⟩

/-! ## An obstruction on any embedded alternating square -/

def scale (n : ℕ) : Rat := 8 ^ (n + 1)

theorem scale_ge_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num : (1 : Rat) ≤ 8)

theorem scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le zero_lt_one (scale_ge_one _)

def window (x y u v : V) : Finset V := {x, y} ∪ {u, v}

def cycleEdges (x y u v : V) : Finset (Finset V) :=
  (({x, y} : Finset V) ×ˢ ({u, v} : Finset V)).image fun t => {t.1, t.2}

def BinaryFloor (F : Rat) : Prop := F = 0 ∨ F = 1

variable {x y u v : V} {F : Rat}

theorem BinaryFloor.bounds (h : BinaryFloor F) : 0 ≤ F ∧ F ≤ 1 := by
  rcases h with rfl | rfl <;> norm_num

local notation "B₀" => scale (Fintype.card V)
local notation "W₀" => window x y u v
local notation "E₀" => cycleEdges x y u v

def witness (G : SimpleGraph V) (x y u v : V) (hF : BinaryFloor F) : Weights G where
  base z := if z ∈ window x y u v then (if z = x then 1 else 2) * B₀ else 8
  factor e := if e ∈ cycleEdges x y u v then 1 / B₀ else 1
  floor := F
  hb := by
    intro z
    have := scale_pos (Fintype.card V)
    split_ifs <;> positivity
  hf := by
    intro e _
    have := scale_pos (Fintype.card V)
    split
    · exact (one_div_pos.mpr this).le
    exact zero_le_one
  hF := hF.bounds.1

/-- The restricted fragment of positive integral bases and contractive,
strictly positive selectivities. -/
def Restricted (p : Weights G) : Prop :=
  (∀ z, ∃ m : ℕ, 1 ≤ m ∧ p.base z = m) ∧
  (∀ e ∈ edges G, 0 < p.factor e ∧ p.factor e ≤ 1) ∧ BinaryFloor p.floor

variable (s : Square G x y u v) (hF : BinaryFloor F)

local notation "p₀" => witness G x y u v hF

theorem witness_restricted : Restricted p₀ := by
  refine ⟨?_, ?_, hF⟩
  · intro z
    let b : ℕ := 8 ^ (Fintype.card V + 1)
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by unfold b; positivity)
    by_cases hw : z ∈ W₀
    · by_cases hx : z = x
      · exact ⟨b, hb, by simp [witness, hx, scale, b, window]⟩
      exact ⟨2*b, by omega, by simp [witness, hw, hx, scale, b]⟩
    exact ⟨8, by decide, by simp [witness, hw]⟩
  · intro e _
    have := scale_pos (Fintype.card V)
    change 0 < (if e ∈ E₀ then 1 / B₀ else 1) ∧ _
    by_cases h : e ∈ E₀
    · simp only [witness, h, ↓reduceIte]
      exact ⟨one_div_pos.mpr this, (div_le_iff₀ this).mpr (by simpa using scale_ge_one (Fintype.card V))⟩
    simp [witness, h]

namespace Square

include s

omit [Fintype V] in
theorem sides : Disjoint ({x, y} : Finset V) {u, v} := by
  simp [s.uy.ne, s.vx.ne, s.xu.ne', s.yv.ne']

omit [Fintype V] in
theorem size : (W₀).card = 4 := by
  rw [window, card_union_of_disjoint s.sides]
  simp [s.xy, s.uv]

theorem four_le : 4 ≤ Fintype.card V := s.size ▸ card_le_univ W₀

theorem cycle_subset : E₀ ⊆ edges G := by
  intro e he
  obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp h
  refine mem_edges.mpr ⟨a, b, ?_, rfl⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact s.xu
  · exact s.vx.symm
  · exact s.uy.symm
  · exact s.yv

omit [Fintype V] in
theorem induced_size (S : Finset V) :
    (edgesIn E₀ S).card = (S ∩ {x, y}).card * (S ∩ {u, v}).card := by
  let A := S ∩ {x, y}
  let D := S ∩ {u, v}
  let f : V × V → Finset V := fun t => {t.1, t.2}
  have h : edgesIn E₀ S = (A ×ˢ D).image f := by
    ext e
    constructor
    · intro he
      obtain ⟨hm, hs⟩ := mem_filter.mp he
      obtain ⟨⟨a, b⟩, ht, rfl⟩ := mem_image.mp hm
      obtain ⟨ha, hb⟩ := mem_product.mp ht
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_inter.mpr ⟨hs (by simp), ha⟩,
        mem_inter.mpr ⟨hs (by simp), hb⟩⟩, rfl⟩
    · intro he
      obtain ⟨⟨a, b⟩, ht, rfl⟩ := mem_image.mp he
      obtain ⟨ha, hb⟩ := mem_product.mp ht
      obtain ⟨ha, ha'⟩ := mem_inter.mp ha
      obtain ⟨hb, hb'⟩ := mem_inter.mp hb
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha', hb'⟩, rfl⟩,
        insert_subset ha (singleton_subset_iff.mpr hb)⟩
  have inj : Set.InjOn f ↑(A ×ˢ D) := by
    rintro ⟨a, b⟩ hab ⟨d, e⟩ hde eq
    have neq (a b : V) (ha : a ∈ A) (hb : b ∈ D) : a ≠ b :=
      fun he => disjoint_left.mp s.sides (mem_inter.mp ha).2 (he.symm ▸ (mem_inter.mp hb).2)
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hd, he⟩ := mem_product.mp hde
    change ({a, b} : Finset V) = {d, e} at eq
    have ad : a = d := (mem_insert.mp (eq ▸ (mem_insert_self a {b}) : a ∈ ({d, e} : Finset V))).resolve_right
      (fun hh => neq a e ha he (mem_singleton.mp hh))
    have be : b = e := mem_singleton.mp ((mem_insert.mp (show b ∈ ({d, e} : Finset V) by
      rw [← eq]; simp)).resolve_left (neq d b hd hb).symm)
    exact Prod.ext ad be
  rw [h, card_image_of_injOn inj, card_product]

omit [Fintype V] in
theorem proper_edges {S : Finset V} (hne : (S ∩ W₀).Nonempty) (hp : (S ∩ W₀) ⊂ W₀) :
    (edgesIn E₀ S).card ≤ (S ∩ W₀).card - 1 := by
  have hs : (S ∩ W₀).card = (S ∩ {x, y}).card + (S ∩ {u, v}).card := by
    rw [window, inter_union_distrib_left, card_union_of_disjoint
      (s.sides.mono inter_subset_right inter_subset_right)]
  have hn := card_pos.mpr hne
  have ht := card_lt_card hp
  rw [s.size] at ht
  have ha := (card_le_card (inter_subset_right (s₁ := S) (s₂ := ({x, y} : Finset V)))).trans card_le_two
  have hb := (card_le_card (inter_subset_right (s₁ := S) (s₂ := ({u, v} : Finset V)))).trans card_le_two
  rw [s.induced_size]
  have : (S ∩ {x, y}).card = 0 ∨ (S ∩ {x, y}).card = 1 ∨ (S ∩ {x, y}).card = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> omega

/-- Closed form, without hypotheses on the other edges of the host. -/
theorem raw_formula (S : Finset V) :
    raw p₀ S = 8 ^ (S \ W₀).card * 2 ^ ((S ∩ W₀).erase x).card *
      (B₀ ^ (S ∩ W₀).card / B₀ ^ (edgesIn E₀ S).card) := by
  have hi : edgesIn (edges G) S ∩ E₀ = edgesIn E₀ S := by
    ext e
    simp only [mem_inter, edgesIn, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨s.cycle_subset h.1, h.2⟩, h.1⟩⟩
  have her : (S ∩ W₀).filter (fun z => ¬z = x) = (S ∩ W₀).erase x := by
    ext z; simp [and_comm]
  unfold raw
  change (∏ z ∈ S, if z ∈ W₀ then (if z = x then (1 : Rat) else 2) * B₀ else 8) *
    (∏ e ∈ edgesIn (edges G) S, if e ∈ E₀ then 1 / B₀ else 1) = _
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, prod_mul_distrib, prod_ite,
    her, prod_ite_mem, hi, prod_const_one, prod_const, prod_const, prod_const, prod_const,
    one_div, inv_pow, div_eq_mul_inv]
  ring

theorem partial_bound {S : Finset V} (hne : 0 < (S ∩ W₀).card) (hp : (S ∩ W₀).card < 4) :
    8 ^ (S \ W₀).card * 2 ^ ((S ∩ W₀).erase x).card * B₀ ≤ raw p₀ S := by
  have hs : S ∩ W₀ ⊂ W₀ := ⟨inter_subset_right, fun h => by
    have := card_le_card h; rw [s.size] at this; omega⟩
  have he := s.proper_edges (card_pos.mp hne) hs
  rw [s.raw_formula hF]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := scale_pos (Fintype.card V)
  rw [le_div_iff₀ (by positivity), ← pow_succ']
  exact pow_le_pow_right₀ (scale_ge_one _) (by omega)

/-- The proper-support bounds also hold with extra outside vertices. -/
theorem proper_raw {S : Finset V} (hne : 0 < (S ∩ W₀).card) (hp : (S ∩ W₀).card < 4) :
    B₀ ≤ raw p₀ S ∧ (2 ≤ (S ∩ W₀).card → 2 * B₀ ≤ raw p₀ S) ∧
      ((3 ≤ (S ∩ W₀).card ∨ (2 ≤ (S ∩ W₀).card ∧ x ∉ S)) → 4 * B₀ ≤ raw p₀ S) := by
  have hmin : (S ∩ W₀).card - 1 ≤ ((S ∩ W₀).erase x).card := by
    by_cases h : x ∈ S ∩ W₀
    · exact (card_erase_of_mem h).symm.le
    rw [erase_eq_of_notMem h]; omega
  have h (m : ℕ) (hm : m ≤ ((S ∩ W₀).erase x).card) : 2 ^ m * B₀ ≤ raw p₀ S := by
    apply le_trans _ (s.partial_bound hF hne hp)
    apply mul_le_mul_of_nonneg_right _ (scale_pos _).le
    simpa using mul_le_mul (one_le_pow₀ (by norm_num : (1 : Rat) ≤ 8) (n := (S \ W₀).card))
      (pow_le_pow_right₀ (by norm_num : (1 : Rat) ≤ 2) hm) (by positivity) (by positivity)
  refine ⟨by simpa using h 0 (Nat.zero_le _), fun h2 => by simpa using h 1 (by omega), fun h3 => ?_⟩
  have hm : 2 ≤ ((S ∩ W₀).erase x).card := by
    rcases h3 with h3 | ⟨h2, hx⟩
    · omega
    rw [erase_eq_of_notMem (fun h => hx (mem_inter.mp h).1)]
    exact h2
  convert h 2 hm using 1; norm_num

theorem mixed {S : Finset V} (hne : 0 < (S ∩ W₀).card) (hp : (S ∩ W₀).card < 4)
    (hm : (S \ W₀).Nonempty) : 8 * B₀ ≤ (physical p₀).card S := by
  apply le_trans _ (show raw p₀ S ≤ (physical p₀).card S from le_max_right _ _)
  apply le_trans _ (s.partial_bound hF hne hp)
  apply mul_le_mul_of_nonneg_right _ (scale_pos _).le
  have h := pow_le_pow_right₀ (by norm_num : (1 : Rat) ≤ 8)
    (show 1 ≤ (S \ W₀).card from card_pos.mpr hm)
  simpa using mul_le_mul h (one_le_pow₀ (by norm_num : (1 : Rat) ≤ 2)
    (n := ((S ∩ W₀).erase x).card)) zero_le_one (by positivity)

/-- Count only square vertices. Two of them force a charged pair, three
force the pair plus a triple, and four force either that same bound in
one child or two disjoint pairs. This also covers arbitrary interleavings
with outside vertices, without requiring the square itself to be a subtree. -/
private theorem plan_bounds (t : JoinTree V) (ht : t.leaves.Nodup)
    (hn : 2 ≤ (t.leafSet ∩ W₀).card) :
    2 * B₀ ≤ COut (physical p₀) t ∧
    (x ∉ t.leafSet → 4 * B₀ ≤ COut (physical p₀) t) ∧
    (3 ≤ (t.leafSet ∩ W₀).card → 6 * B₀ ≤ COut (physical p₀) t) := by
  induction t with
  | leaf z =>
    have h := card_le_card (inter_subset_left (s₁ := (JoinTree.leaf z).leafSet) (s₂ := W₀))
    simp only [JoinTree.leafSet_leaf, card_singleton] at h hn
    omega
  | join l r il ir =>
    rw [JoinTree.leafSet_join] at hn ⊢
    rw [COut_join]
    let S := l.leafSet ∪ r.leafSet
    have hd := children_leafSets_disjoint l r ht
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp ht
    have he : (S ∩ W₀).card = (l.leafSet ∩ W₀).card + (r.leafSet ∩ W₀).card := by
      unfold S
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
    have hp := scale_pos (Fintype.card V)
    have hL := costNonneg (physical p₀) (charge_nonneg _) l
    have hR := costNonneg (physical p₀) (charge_nonneg _) r
    have hS := charge_nonneg p₀ S
    change 2 ≤ (S ∩ W₀).card at hn
    change 2 * B₀ ≤ (physical p₀).card S + _ + _ ∧ (x ∉ S → 4 * B₀ ≤ (physical p₀).card S + _ + _) ∧
      (3 ≤ (S ∩ W₀).card → 6 * B₀ ≤ (physical p₀).card S + _ + _)
    by_cases h : (S ∩ W₀).card < 4
    · obtain ⟨_, h2, h4⟩ := s.proper_raw hF (show 0 < (S ∩ W₀).card by omega) h
      have hc : raw p₀ S ≤ (physical p₀).card S := le_max_right _ _
      refine ⟨by linarith [h2 hn], fun hx => by linarith [h4 (.inr ⟨hn, hx⟩)], fun h3 => ?_⟩
      have := h4 (.inl h3)
      by_cases hl2 : 2 ≤ (l.leafSet ∩ W₀).card
      · linarith [(il hl hl2).1]
      linarith [(ir hr (by omega)).1]
    have big : 6 * B₀ ≤ (physical p₀).card S + COut (physical p₀) l + COut (physical p₀) r := by
      by_cases hl3 : 3 ≤ (l.leafSet ∩ W₀).card
      · linarith [(il hl (by omega)).2.2 hl3]
      by_cases hr3 : 3 ≤ (r.leafSet ∩ W₀).card
      · linarith [(ir hr (by omega)).2.2 hr3]
      obtain ⟨ll, la, _⟩ := il hl (by omega)
      obtain ⟨rl, ra, _⟩ := ir hr (by omega)
      by_cases hx : x ∈ l.leafSet
      · linarith [ra (disjoint_left.mp hd hx)]
      linarith [la hx]
    exact ⟨by linarith, fun _ => by linarith, fun _ => big⟩

theorem physical_lower (t : JoinTree V) (ht : IsValidPlan (physical p₀) t) :
    6 * B₀ ≤ COut (physical p₀) t := by
  have he : (t.leafSet ∩ W₀).card = 4 := by rw [ht.1.2, univ_inter, s.size]
  exact (s.plan_bounds hF t ht.1.1 (by omega)).2.2 (by omega)

theorem pair_charge {z : V} (hz : z ∈ ({u, v} : Finset V)) : charge p₀ {x, z} = 2 * B₀ := by
  have h1 : x ∈ ({x, y} : Finset V) := mem_insert_self _ _
  have h2 := disjoint_left.mp s.sides h1
  have h3 := disjoint_right.mp s.sides hz
  have hxz : x ≠ z := fun e => h2 (e.symm ▸ hz)
  have hs : ({x, z} : Finset V) ⊆ W₀ := insert_subset (mem_union_left _ h1)
    (singleton_subset_iff.mpr (mem_union_right _ hz))
  have hL : ({x, z} : Finset V) ∩ {x, y} = {x} := by
    ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    simp only [mem_insert, mem_singleton] at h3
    grind
  have hR : ({x, z} : Finset V) ∩ {u, v} = {z} := by
    ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    simp only [mem_insert, mem_singleton] at h2 hz
    grind
  have rawEq : raw p₀ {x, z} = 2 * B₀ := by
    rw [s.raw_formula hF, s.induced_size, hL, hR, inter_eq_left.mpr hs,
      sdiff_eq_empty_iff_subset.mpr hs]
    have hn := (scale_pos (Fintype.card V)).ne'
    simp [hxz]
    rw [pow_two, mul_div_cancel_right₀ _ hn]
  rw [charge, rawEq, max_eq_right]
  exact hF.bounds.2.trans (by linarith [scale_ge_one (Fintype.card V)])

theorem containing_charge {S : Finset V} (hs : W₀ ⊆ S) :
    charge p₀ S = 8 ^ (S.card - 4 + 1) := by
  have h1 : ({x, y} : Finset V) ⊆ S := subset_union_left.trans hs
  have h2 : ({u, v} : Finset V) ⊆ S := subset_union_right.trans hs
  have hx : x ∈ W₀ := by simp [window]
  have he : (edgesIn E₀ S).card = 4 := by
    rw [s.induced_size, inter_eq_right.mpr h1, inter_eq_right.mpr h2]
    simp [s.xy, s.uv]
  have hr : raw p₀ S = 8 ^ (S.card - 4 + 1) := by
    rw [s.raw_formula hF, inter_eq_right.mpr hs, he, card_sdiff_of_subset hs,
      card_erase_of_mem hx, s.size, div_self (pow_ne_zero _ (scale_pos _).ne'), pow_succ 8 (S.card - 4)]
    norm_num
  rw [charge, hr, max_eq_right]
  exact hF.bounds.2.trans (one_le_pow₀ (by norm_num))

end Square

def tailCost (k : ℕ) : Rat := ∑ t ∈ range k, 8 ^ (t + 1)

theorem tailCost_eq (k : ℕ) : tailCost k = (8 ^ (k + 1) - 8) / 7 := by
  induction k with
  | zero => norm_num [tailCost]
  | succ k ih =>
    have h : tailCost (k+1) = tailCost k + 8 ^ (k + 1) := sum_range_succ _ k
    rw [h, ih, pow_succ 8 (k+1)]
    ring

theorem geometric (n : ℕ) (hn : 4 ≤ n) :
    4 * scale n + (∑ t ∈ range (n - 3), (8 : Rat) ^ (t + 1)) < 5 * scale n ∧
      5 * scale n < 6 * scale n := by
  have h : tailCost (n - 3) < scale n := by
    rw [tailCost_eq, show n - 3 + 1 = n - 2 by omega]
    have hp : (8 : Rat) ^ (n - 2) ≤ scale n :=
      pow_le_pow_right₀ (by norm_num : (1 : Rat) ≤ 8) (by omega)
    linarith [scale_pos n]
  change 4 * scale n + tailCost (n-3) < _ ∧ _
  constructor <;> linarith [scale_pos n]

namespace Square

local notation "pᵣ" => relaxed G c (charge p₀)

private theorem leaf_on (p : Problem V) (z : V) : On p {z} (.leaf z) :=
  ⟨JoinTree.leafSet_leaf z, by simp, trivial⟩

private theorem cherry {a b : V} (hab : G.Adj a b) :
    On pᵣ {a, b} (.join (.leaf a) (.leaf b)) :=
  on_join (by simp) (by simp [hab.ne])
    ⟨a, mem_singleton_self _, b, mem_singleton_self _, Or.inl hab⟩ (leaf_on _ _) (leaf_on _ _)

include s

/-- The two cherries use distinct physical leaves. Only their prices reuse `x`. -/
private theorem seed (he : c x = c y) :
    ∃ t, On pᵣ W₀ t ∧ COut pᵣ t ≤ 4 * B₀ + tailCost ((W₀).card - 4 + 1) := by
  let l := JoinTree.join (.leaf x) (.leaf u)
  let r := JoinTree.join (.leaf y) (.leaf v)
  have hl : On pᵣ {x, u} l := cherry hF s.xu
  have hr : On pᵣ {y, v} r := cherry hF s.yv
  have hu : ({x, u} : Finset V) ∪ {y, v} = W₀ := by ext; simp [window]; tauto
  have hd : Disjoint ({x, u} : Finset V) {y, v} := by
    simp [s.xy.symm, s.uy.ne', s.vx.ne, s.uv.symm]
  have edge : HasCrossingEdge pᵣ {x, u} {y, v} :=
    ⟨u, by simp, y, by simp, Or.inl s.uy⟩
  have e : countVec c {x, v} = countVec c {y, v} :=
    replace_count (by simp [s.vx.ne']) (by simp [s.yv.ne]) he
  have hL : (pᵣ).card {x, u} ≤ 2 * B₀ :=
    (price_le c (charge p₀) {x, u}).trans_eq (s.pair_charge hF (by simp))
  have hR : (pᵣ).card {y, v} ≤ 2 * B₀ := by
    change price c (charge p₀) (countVec c {y, v}) ≤ _
    rw [← e]
    exact (price_le c (charge p₀) {x, v}).trans_eq (s.pair_charge hF (by simp))
  have hW : (pᵣ).card W₀ ≤ 8 := by
    apply (price_le c (charge p₀) W₀).trans
    rw [s.containing_charge hF (Subset.refl _), s.size]
    norm_num
  refine ⟨.join l r, on_join hu hd edge hl hr, ?_⟩
  rw [COut_join, hl.1, hr.1, hu, s.size]
  simp only [l, r, COut_join, COut_leaf, JoinTree.leafSet_leaf, singleton_union, add_zero]
  have ht : tailCost (4-4+1) = 8 := by norm_num [tailCost]
  rw [ht]; linarith

/-- Continue with a boundary edge until the entire connected host is used. -/
private theorem extend (hg : G.Connected) {S : Finset V} (hs : W₀ ⊆ S) {t : JoinTree V}
    (ht : On pᵣ S t) (hb : COut pᵣ t ≤ 4 * B₀ + tailCost (S.card - 4 + 1)) :
    ∃ T, On pᵣ univ T ∧ COut pᵣ T ≤ 4 * B₀ + tailCost (Fintype.card V - 3) := by
  have h4 : 4 ≤ S.card := s.size ▸ card_le_card hs
  by_cases hall : S = univ
  · subst S
    rw [card_univ] at hb h4
    rw [show Fintype.card V - 3 = Fintype.card V - 4 + 1 by omega]
    exact ⟨t, ht, hb⟩
  obtain ⟨a, ha, b, hbS, hab⟩ := frontier hg (card_pos.mp (by omega)) hall
  have hu : S ∪ {b} = insert b S := by simp
  have ho : On pᵣ (insert b S) (.join t (.leaf b)) :=
    on_join hu (disjoint_singleton_right.mpr hbS) ⟨a, ha, b, mem_singleton_self _, Or.inl hab⟩
      ht (leaf_on _ _)
  have hs' := hs.trans (subset_insert b S)
  have hc : (insert b S).card - 4 = S.card - 4 + 1 := by rw [card_insert_of_notMem hbS]; omega
  apply extend hg hs' ho
  rw [COut_join, ht.1, JoinTree.leafSet_leaf, hu, COut_leaf, hc]
  have hprice : (pᵣ).card (insert b S) ≤ 8 ^ (S.card - 4 + 1 + 1) := by
    apply (price_le c (charge p₀) _).trans
    rw [s.containing_charge hF hs', hc]
  have htau : tailCost (S.card - 4 + 1 + 1) = tailCost (S.card - 4 + 1) +
      8 ^ (S.card - 4 + 1 + 1) := sum_range_succ _ _
  rw [htau]; linarith
termination_by Fintype.card V - S.card
decreasing_by
  have hle := card_le_univ (insert b S)
  rw [card_insert_of_notMem hbS] at hle ⊢
  omega

theorem quotient_upper (hg : G.Connected) (ht : Twins G c) (he : c x = c y) :
    quotient ht (charge p₀) ≤ 4 * B₀ + ∑ t ∈ range (Fintype.card V - 3), (8 : Rat) ^ (t + 1) := by
  obtain ⟨t, ho, hb⟩ := s.seed hF he
  obtain ⟨T, hv, hcost⟩ := s.extend hF hg (Subset.refl _) ho hb
  exact (lower (layout ht (charge p₀)) univ T hv).trans hcost

end Square

/-! ## Universal exactness iff every incidence matching has size at most one -/

/-- Singleton labels give existence of a physical optimum independently of
any condition on the proposed quotient. -/
theorem optimum_exists (hg : G.Connected) : ∃ z, IsOptimumValue (physical p) z := by
  let d := Fintype.equivFin V
  have ht : Twins G d := by
    intro x y z he _ _
    rw [d.injective he]
  have hs : Safe G d := by
    intro i h
    obtain ⟨x, hx, y, hy, u, v, s⟩ := matching_square ht h
    exact s.xy (d.injective ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm))
  exact ⟨_, exact_of_safe p hg ht hs⟩

/-- Quantitative necessity for each floor separately. The exhibited value
`z` is an attained physical optimum, not merely a bound on a relaxation. -/
theorem counterexample (hg : G.Connected) (ht : Twins G c) (h : ¬ Safe G c)
    (hf : BinaryFloor F) :
    ∃ (w : Weights G) (z : Rat), w.floor = F ∧ Restricted w ∧ IsOptimumValue (physical w) z ∧
      quotient ht (charge w) ≤ 4 * B₀ + tailCost (Fintype.card V - 3) ∧
      4 * B₀ + tailCost (Fintype.card V - 3) < 5 * B₀ ∧ 5 * B₀ < 6 * B₀ ∧ 6 * B₀ ≤ z := by
  unfold Safe at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, hx, y, hy, u, v, s⟩ := matching_square ht hi
  obtain ⟨z, hz⟩ := optimum_exists (witness G x y u v hf) hg
  obtain ⟨t, hv, he⟩ := hz.1
  have hm := geometric _ s.four_le
  exact ⟨_, z, rfl, witness_restricted hf, hz,
    s.quotient_upper hf hg ht ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm),
    hm.1, hm.2, (s.physical_lower hf t hv).trans_eq he⟩

/-- Even fixing either binary floor and restricting all bases and edge
weights to the paper’s narrow fragment leaves the same criterion. -/
theorem twin_iff_restricted (hg : G.Connected) (ht : Twins G c) (hf : BinaryFloor F) :
    (∀ w : Weights G, w.floor = F → Restricted w →
      IsOptimumValue (physical w) (quotient ht (charge w))) ↔ Safe G c := by
  refine ⟨fun h => ?_, fun hs w _ _ => exact_of_safe w hg ht hs⟩
  by_contra hn
  obtain ⟨w, z, hw, hr, hz, hq, hl, hm, hu⟩ := counterexample hg ht hn hf
  obtain ⟨t, hv, he⟩ := (h w hw hr).1
  exact (not_lt_of_ge ((hz.2 t hv).trans_eq he)) ((hq.trans_lt hl).trans (hm.trans_le hu))

/-- `thm:twin-iff`: the full count DP with orbit minima is physically
attained and optimal for all nonnegative factorizations exactly on safe
partitions. -/
theorem twin_iff (hg : G.Connected) (ht : Twins G c) :
    (∀ w : Weights G, IsOptimumValue (physical w) (quotient ht (charge w))) ↔ Safe G c :=
  ⟨fun h => (twin_iff_restricted hg ht (F := 0) (Or.inl rfl)).mp (fun w _ _ => h w),
   fun hs w => exact_of_safe w hg ht hs⟩

end

end JoinOrder.TwinIFF

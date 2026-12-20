import JoinOrder.QueryGraph

/-!
# Exact join ordering by weighted twin counts

A class induces either a clique or an independent set. Between distinct classes
all pairs agree on adjacency. Costs need only factor through the count vector.
The recurrence enumerates left sub-vectors, not sets of vertices or plans;
every minimizing split can be lifted on *any* representative support.
-/

namespace JoinOrder.WeightedTwin

open Finset QueryGraph
open SimpleGraph (reachable_iff_reflTransGen)

variable {r : ℕ} {V : Type*}

/-- Multiplicity of each class in a support. -/
def countVec (cls : V → Fin r) (S : Finset V) (i : Fin r) : ℕ :=
  (S.filter fun x => cls x = i).card

def total (k : Fin r → ℕ) : ℕ := ∑ i, k i

@[simp] theorem total_countVec (cls : V → Fin r) (S : Finset V) :
    total (countVec cls S) = S.card :=
  (card_eq_sum_card_fiberwise (f := cls) (t := univ) (s := S) fun _ _ => mem_univ _).symm

theorem countVec_pos {cls : V → Fin r} {S : Finset V} {i : Fin r} :
    0 < countVec cls S i ↔ ∃ x ∈ S, cls x = i := by
  simp [countVec, card_pos, Finset.Nonempty]

variable [DecidableEq V]

theorem countVec_union (cls : V → Fin r) {L R : Finset V} (hd : Disjoint L R) :
    countVec cls (L ∪ R) = countVec cls L + countVec cls R := by
  funext i
  rw [countVec, filter_union]
  exact card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))

/-- Choose a subset of the required size independently inside each fiber. -/
theorem lift_split {cls : V → Fin r} {S : Finset V} {a b : Fin r → ℕ}
    (hab : a + b = countVec cls S) :
    ∃ L R, L ∪ R = S ∧ Disjoint L R ∧ countVec cls L = a ∧ countVec cls R = b := by
  have hle : a ≤ countVec cls S := hab ▸ fun i => Nat.le_add_right (a i) (b i)
  choose T hsub hcard using fun i => exists_subset_card_eq
    (show a i ≤ (S.filter fun x => cls x = i).card from hle i)
  let L := S.filter fun x => x ∈ T (cls x)
  have hL : L ⊆ S := filter_subset _ _
  have hcount : countVec cls L = a := by
    funext i
    suffices L.filter (fun x => cls x = i) = T i by rw [countVec, this, hcard]
    ext x
    constructor
    · intro hx
      obtain ⟨hxL, hi⟩ := mem_filter.mp hx
      exact hi ▸ (mem_filter.mp hxL).2
    · intro hx
      obtain ⟨hxS, hi⟩ := mem_filter.mp (hsub i hx)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxS, hi.symm ▸ hx⟩, hi⟩
  refine ⟨L, S \ L, union_sdiff_of_subset hL, disjoint_sdiff, hcount, ?_⟩
  apply add_left_cancel (a := a)
  rw [hab, ← hcount, ← countVec_union cls disjoint_sdiff, union_sdiff_of_subset hL]

variable [Fintype V] {p : Problem V}

/-- Adjacency of two distinct vertices with respective labels `i` and `j`. -/
def Linked (G : SimpleGraph (Fin r)) (isTrueTwin : Fin r → Bool) (i j : Fin r) : Prop :=
  G.Adj i j ∨ i = j ∧ isTrueTwin i = true

/-- Only distinct vertices matter to joins of disjoint supports. The simple
class graph records inter-class edges; a Boolean handles the diagonal. -/
structure Layout (p : Problem V) (r : ℕ) where
  cls : V → Fin r
  graph : SimpleGraph (Fin r)
  isTrueTwin : Fin r → Bool
  charge : (Fin r → ℕ) → Rat
  adj_iff : ∀ {x y}, x ≠ y → (CrossAdj p x y ↔ Linked graph isTrueTwin (cls x) (cls y))
  card_eq : ∀ S, p.card S = charge (countVec cls S)

/-- Nonempty connected active graph, with the independent-class exception. -/
def Connected (d : Layout p r) (k : Fin r → ℕ) : Prop :=
  (d.graph.induce {i | 0 < k i}).Connected ∧
  ∀ i, 2 ≤ k i → (∀ j, 0 < k j → j = i) → d.isTrueTwin i = true

/-- An active inter-class edge or a true class active on both sides. -/
def Crossing (d : Layout p r) (a b : Fin r → ℕ) : Prop :=
  ∃ i, 0 < a i ∧ ∃ j, 0 < b j ∧ Linked d.graph d.isTrueTwin i j

theorem crossing_iff (d : Layout p r) {L R : Finset V} (hd : Disjoint L R) :
    HasCrossingEdge p L R ↔ Crossing d (countVec d.cls L) (countVec d.cls R) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hne : x ≠ y := fun he => disjoint_left.mp hd hx (he.symm ▸ hy)
    exact ⟨_, countVec_pos.mpr ⟨x, hx, rfl⟩, _, countVec_pos.mpr ⟨y, hy, rfl⟩,
      (d.adj_iff hne).mp hxy⟩
  · rintro ⟨i, hi, j, hj, h⟩
    obtain ⟨x, hx, rfl⟩ := countVec_pos.mp hi
    obtain ⟨y, hy, rfl⟩ := countVec_pos.mp hj
    have hne : x ≠ y := fun he => disjoint_left.mp hd hx (he.symm ▸ hy)
    exact ⟨x, hx, y, hy, (d.adj_iff hne).mpr h⟩

/-- A surjective graph quotient may collapse edges to points. When every edge
of the quotient lifts between arbitrary representatives, only connectivity
*in the original graph* of pairs in each fiber remains to be checked. -/
private theorem connected_quotient {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : X → Y) (hs : Function.Surjective f)
    (project : ∀ x y, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y)
    (lift : ∀ x y, H.Adj (f x) (f y) → G.Adj x y) :
    G.Connected ↔ H.Connected ∧ ∀ x y, f x = f y → G.Reachable x y := by
  constructor
  · intro h
    refine ⟨{ preconnected := ?_, nonempty := h.nonempty.map f }, fun x y _ => h.preconnected x y⟩
    intro i j
    obtain ⟨x, rfl⟩ := hs i
    obtain ⟨y, rfl⟩ := hs j
    have path := h.preconnected x y
    rw [reachable_iff_reflTransGen] at path ⊢
    refine Relation.ReflTransGen.lift' (r := G.Adj) (p := H.Adj) f ?_ x y path
    intro u v huv
    rcases project u v huv with e | e
    · exact Relation.ReflTransGen.single e
    · change Relation.ReflTransGen H.Adj (f u) (f v)
      rw [e]
  · rintro ⟨h, hf⟩
    obtain ⟨i⟩ := h.nonempty
    obtain ⟨z, _⟩ := hs i
    refine { preconnected := ?_, nonempty := ⟨z⟩ }
    intro x y
    suffices ∀ j, H.Reachable (f x) j → ∀ v, f v = j → G.Reachable x v from
      this _ (h.preconnected _ _) y rfl
    intro j path
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact fun v hv => hf x v hv.symm
    | @tail a b _ hab ih =>
      intro v hv
      obtain ⟨u, hu⟩ := hs a
      exact (ih u hu).trans (lift u v (by rwa [hu, hv])).reachable

/-- A support is connected iff its active classes are connected and a sole
active class of multiplicity at least two is a clique. In a multi-class
support, two copies of an independent class can use a common neighbor. -/
theorem connected_iff (d : Layout p r) (S : Finset V) :
    ((queryGraph p).induce (↑S : Set V)).Connected ↔ Connected d (countVec d.cls S) := by
  let G := (queryGraph p).induce (↑S : Set V)
  let A := {i | 0 < countVec d.cls S i}
  let H := d.graph.induce A
  let f : (↑S : Set V) → A := fun x => ⟨d.cls x, countVec_pos.mpr ⟨x, x.property, rfl⟩⟩
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨x, hx, hi⟩ := countVec_pos.mp i.property
    exact ⟨⟨x, hx⟩, Subtype.ext hi⟩
  have proj : ∀ x y, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y := by
    intro x y h
    exact Or.imp_right (fun h => Subtype.ext h.1) ((d.adj_iff h.1).mp h.2)
  have lift : ∀ x y, H.Adj (f x) (f y) → G.Adj x y := by
    intro x y h
    have hne : x.val ≠ y.val := fun e => h.ne (congrArg f (Subtype.ext e))
    exact ⟨hne, (d.adj_iff hne).mpr (.inl h)⟩
  rw [connected_quotient f hs proj lift, Connected]
  apply and_congr_right
  intro hH
  constructor
  · intro hf i hi only
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hi
    obtain ⟨hxS, hxi⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyi⟩ := mem_filter.mp hy
    have path := hf ⟨x, hxS⟩ ⟨y, hyS⟩ (Subtype.ext (hxi.trans hyi.symm))
    obtain ⟨z, hz⟩ := path.nonempty_neighborSet_left (fun e => hxy (congrArg Subtype.val e))
    have hzi := only _ (f z).property
    have edge : G.Adj ⟨x, hxS⟩ z := hz
    rcases (d.adj_iff edge.1).mp edge.2 with h | h
    · exact (h.ne (hxi.trans hzi.symm)).elim
    · exact hxi ▸ h.2
  · intro ht x y he
    by_cases hxy : x.val = y.val
    · rw [Subtype.ext hxy]
    have eq : d.cls x = d.cls y := congrArg Subtype.val he
    by_cases only : ∀ j, 0 < countVec d.cls S j → j = d.cls x
    · have hsize : 2 ≤ countVec d.cls S (d.cls x) := one_lt_card.mpr
        ⟨x, mem_filter.mpr ⟨x.property, rfl⟩, y, mem_filter.mpr ⟨y.property, eq.symm⟩, hxy⟩
      exact SimpleGraph.Adj.reachable (G := G)
        ⟨hxy, (d.adj_iff hxy).mpr (.inr ⟨eq, ht _ hsize only⟩)⟩
    · push Not at only
      obtain ⟨j, hj, hjx⟩ := only
      have path := hH.preconnected (f x) ⟨j, hj⟩
      obtain ⟨i, hi⟩ := path.nonempty_neighborSet_left
        (fun e => hjx (congrArg Subtype.val e.symm))
      obtain ⟨z, rfl⟩ := hs i
      exact (lift x z hi).reachable.trans (lift y z (by rw [← he]; exact hi)).symm.reachable

/-! ## The count-vector recurrence -/

/-- Both children must be connected (hence nonempty). No vertex sets occur here. -/
structure Split (d : Layout p r) (k a b : Fin r → ℕ) : Prop where
  sum : a + b = k
  left : Connected d a
  right : Connected d b
  crossing : Crossing d a b

variable {d : Layout p r} {k a b : Fin r → ℕ}

theorem Connected.total_pos (h : Connected d k) : 0 < total k := by
  obtain ⟨i⟩ := h.1.nonempty
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, i.property⟩

theorem Split.smaller (s : Split d k a b) : total a < total k ∧ total b < total k := by
  have h : total a + total b = total k := by
    rw [← s.sum]
    simp [total, sum_add_distrib]
  have := s.left.total_pos
  have := s.right.total_pos
  omega

/-- Enumerate one vector per split: the right side is forced by subtraction. -/
noncomputable def splits (d : Layout p r) (k : Fin r → ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun i => range (k i + 1)).filter fun a =>
    Connected d a ∧ Connected d (k - a) ∧ Crossing d a (k - a)

theorem mem_splits : a ∈ splits d k ↔ Split d k a (k - a) := by
  classical
  simp only [splits, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle, hl, hr, hc⟩
    exact ⟨funext (fun i => Nat.add_sub_of_le (hle i)), hl, hr, hc⟩
  · intro s
    exact ⟨s.sum ▸ fun i => Nat.le_add_right (a i) ((k - a) i), s.left, s.right, s.crossing⟩

private theorem Split.sub_eq (s : Split d k a b) : k - a = b := by
  rw [← s.sum]
  funext i
  exact Nat.add_sub_cancel_left _ _

noncomputable def splitMin (h : (splits d k).Nonempty)
    (f : {a // a ∈ splits d k} → Rat) : Rat :=
  ((splits d k).attach.image f).min' (image_nonempty.mpr h.attach)

/-- Root-inclusive cost. The empty minimum branch returns zero for leaves;
its value on empty or disconnected vectors is unused. -/
noncomputable def D (d : Layout p r) (k : Fin r → ℕ) : Rat :=
  if h : (splits d k).Nonempty then
    d.charge k + splitMin h (fun a => D d a.val + D d (k - a.val))
  else 0
termination_by total k
decreasing_by
  · exact (mem_splits.mp a.property).smaller.1
  · exact (mem_splits.mp a.property).smaller.2

theorem D_one (d : Layout p r) (hk : total k = 1) : D d k = 0 := by
  rw [D, dite_eq_right]
  rintro ⟨a, ha⟩
  have s := mem_splits.mp ha
  have := s.left.total_pos
  have := s.smaller.1
  omega

theorem D_step (h : (splits d k).Nonempty) :
    D d k = d.charge k + splitMin h (fun a => D d a.val + D d (k - a.val)) := by
  rw [D, dite_eq_left h]

theorem D_le_split (s : Split d k a b) :
    D d k ≤ d.charge k + (D d a + D d b) := by
  have ha : a ∈ splits d k := mem_splits.mpr (by rw [s.sub_eq]; exact s)
  rw [D_step ⟨a, ha⟩]
  apply add_le_add_right
  apply min'_le
  exact mem_image.mpr ⟨⟨a, ha⟩, mem_attach _ _, by dsimp; rw [s.sub_eq]⟩

theorem D_eq_split (h : (splits d k).Nonempty) :
    ∃ a b, Split d k a b ∧ D d k = d.charge k + (D d a + D d b) := by
  let f : {a // a ∈ splits d k} → Rat := fun a => D d a.val + D d (k - a.val)
  have hmin : splitMin h f ∈ (splits d k).attach.image f := min'_mem _ _
  obtain ⟨a, _, ha⟩ := mem_image.mp hmin
  exact ⟨_, _, mem_splits.mp a.property, (D_step h).trans (congrArg (d.charge k + ·) ha.symm)⟩

/-! ## Projection, existence of splits and attainment -/

theorem project_split (d : Layout p r) {S L R : Finset V}
    (hu : L ∪ R = S) (hd : Disjoint L R) (hc : HasCrossingEdge p L R)
    (hl : ((queryGraph p).induce (↑L : Set V)).Connected)
    (hr : ((queryGraph p).induce (↑R : Set V)).Connected) :
    Split d (countVec d.cls S) (countVec d.cls L) (countVec d.cls R) :=
  ⟨by rw [← hu, countVec_union d.cls hd], (connected_iff d L).mp hl,
    (connected_iff d R).mp hr, (crossing_iff d hd).mp hc⟩

/-- Every valid plan projects to the recurrence with unchanged join charges. -/
theorem lower (d : Layout p r) (S : Finset V) : Lower p S (D d (countVec d.cls S)) := by
  intro t
  induction t generalizing S with
  | leaf v =>
    intro h
    rw [← h.1, COut_leaf, D_one d (by simp)]
  | join l r ihl ihr =>
    intro h
    obtain ⟨hl, hr, hs⟩ := joinChildren h
    have split := project_split d hs.1 hs.2.1 hs.2.2.1
      (connected_support hl.2.1 hl.2.2) (connected_support hr.2.1 hr.2.2)
    rw [COut_join, hs.1, d.card_eq, add_assoc]
    exact (D_le_split split).trans (add_le_add_right (add_le_add (ihl _ hl) (ihr _ hr)) _)

/-- A nontrivial connected support admits a split: delete a non-cut vertex. -/
theorem splits_nonempty (d : Layout p r) {S : Finset V}
    (hc : Connected d (countVec d.cls S)) (hsize : 1 < S.card) :
    (splits d (countVec d.cls S)).Nonempty := by
  let G := (queryGraph p).induce (↑S : Set V)
  have hG : G.Connected := (connected_iff d S).mpr hc
  have : Nontrivial (↑S : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp hsize)
  obtain ⟨x, hrest⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let R := S.erase x.val
  let f : G.induce {x}ᶜ →g (queryGraph p).induce (↑R : Set V) :=
    { toFun := fun y => ⟨y.val.val, mem_erase.mpr
        ⟨fun e => y.property (Subtype.ext e), y.val.property⟩⟩
      map_rel' := fun h => h }
  have hR : ((queryGraph p).induce (↑R : Set V)).Connected := by
    apply hrest.map f
    intro y
    obtain ⟨hne, hy⟩ := mem_erase.mp y.property
    exact ⟨⟨⟨y, hy⟩, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
  have hL : ((queryGraph p).induce (↑({x.val} : Finset V) : Set V)).Connected := by
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  obtain ⟨y, hy⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr
    (hG.preconnected.not_isIsolated x)
  have hcros : HasCrossingEdge p {x.val} R :=
    ⟨x, mem_singleton_self _, y, mem_erase.mpr ⟨fun e => hy.ne' (Subtype.ext e), y.property⟩, hy.2⟩
  have s := project_split d (S := S) (by rw [singleton_union]; exact insert_erase x.property)
    (disjoint_singleton_left.mpr (notMem_erase _ _)) hcros hL hR
  exact ⟨_, mem_splits.mpr (by rw [s.sub_eq]; exact s)⟩

private theorem on_join {S L R : Finset V} {l r : JoinTree V}
    (hu : L ∪ R = S) (hd : Disjoint L R) (hc : HasCrossingEdge p L R)
    (hl : On p L l) (hr : On p R r) : On p S (.join l r) := by
  refine ⟨by rw [JoinTree.leafSet_join, hl.1, hr.1, hu], ?_, ?_⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    refine ⟨hl.2.1, hr.2.1, fun x hx y hy he => ?_⟩
    subst y
    rw [← hl.1, ← hr.1] at hd
    exact disjoint_left.mp hd (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  · exact ⟨by rw [hl.1, hr.1]; exact hc, hl.2.2, hr.2.2⟩

private theorem realize (d : Layout p r) {S : Finset V} (hc : Connected d (countVec d.cls S)) :
    ∃ t, On p S t ∧ COut p t = D d (countVec d.cls S) := by
  by_cases hone : S.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.mp hone
    exact ⟨.leaf v, ⟨JoinTree.leafSet_leaf v, by simp, trivial⟩,
      (D_one d (by simp)).symm⟩
  have hpos := hc.total_pos
  rw [total_countVec] at hpos
  obtain ⟨a, b, s, hopt⟩ := D_eq_split (splits_nonempty d hc (by omega))
  obtain ⟨L, R, hu, hd, hL, hR⟩ := lift_split s.sum
  obtain ⟨l, hl, hcl⟩ := realize d (S := L) (by rw [hL]; exact s.left)
  obtain ⟨r, hr, hcr⟩ := realize d (S := R) (by rw [hR]; exact s.right)
  have edge := (crossing_iff d hd).mpr (by rw [hL, hR]; exact s.crossing)
  refine ⟨.join l r, on_join hu hd edge hl hr, ?_⟩
  rw [COut_join, hl.1, hr.1, hu, d.card_eq, hcl, hcr, hL, hR, hopt, add_assoc]
termination_by S.card
decreasing_by
  · simpa only [← hL, total_countVec] using s.smaller.1
  · simpa only [← hR, total_countVec] using s.smaller.2

/-- The count optimum is attained on every representative of a connected state. -/
theorem attained (d : Layout p r) {S : Finset V} (hc : Connected d (countVec d.cls S)) :
    Attained p S (D d (countVec d.cls S)) :=
  ⟨realize d hc, lower d S⟩

/-- Exact root-inclusive optimum on a connected query, with no plan certificate. -/
theorem exists_optimal (d : Layout p r) (hc : (queryGraph p).Connected) :
    ∃ t, IsOptimalPlan p t ∧ COut p t = D d (countVec d.cls univ) := by
  have hfull : Connected d (countVec d.cls univ) := by
    rw [← connected_iff, coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hc
  obtain ⟨⟨t, ht, hcost⟩, hlower⟩ := attained d hfull
  refine ⟨t, ⟨on_univ_iff_valid.mp ht, fun u hu => ?_⟩, hcost⟩
  rw [hcost]
  exact hlower u (on_univ_iff_valid.mpr hu)

/-! ## Class-factorized cardinalities -/

variable (G : SimpleGraph (Fin r)) (isTrueTwin : Fin r → Bool)
  (F : Rat) (base : Fin r → Rat) (factor : Fin r → Fin r → Rat)

/-- The diagonal factor is used once per pair in a clique class. Between
classes only the upper triangle is read, once per edge of the blow-up.
The floor applies to the whole product, not to the individual factors. -/
noncomputable def weightedCost (k : Fin r → ℕ) : Rat := by
  classical
  exact max F (∏ i, base i ^ k i *
    (if isTrueTwin i then factor i i ^ (k i).choose 2 else 1) *
    ∏ j ∈ univ.filter (fun j => i < j ∧ G.Adj i j), factor i j ^ (k i * k j))

theorem weightedCost_nonneg (hb : ∀ i, 0 ≤ base i) (hf : ∀ i j, 0 ≤ factor i j)
    (k : Fin r → ℕ) : 0 ≤ weightedCost G isTrueTwin F base factor k := by
  classical
  unfold weightedCost
  apply le_max_of_le_right
  refine prod_induction _ (0 ≤ ·) (fun _ _ => mul_nonneg) zero_le_one fun i _ => ?_
  refine mul_nonneg (mul_nonneg (pow_nonneg (hb i) _) ?_) ?_
  · split
    · exact pow_nonneg (hf i i) _
    · exact zero_le_one
  · exact prod_induction _ (0 ≤ ·) (fun _ _ => mul_nonneg) zero_le_one
      fun j _ => pow_nonneg (hf i j) _

/-- The canonical weighted blow-up, including empty classes. -/
noncomputable def weightedProblem (cls : V → Fin r) : Problem V where
  Adj x y := x ≠ y ∧ Linked G isTrueTwin (cls x) (cls y)
  card S := weightedCost G isTrueTwin F base factor (countVec cls S)

noncomputable def weightedLayout (cls : V → Fin r) :
    Layout (weightedProblem G isTrueTwin F base factor cls) r where
  cls := cls
  graph := G
  isTrueTwin := isTrueTwin
  charge := weightedCost G isTrueTwin F base factor
  adj_iff := by
    intro x y hne
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · rcases h with e | ⟨e, ht⟩
        · exact .inl e.symm
        · exact .inr ⟨e.symm, e ▸ ht⟩
    · exact fun h => .inl ⟨hne, h⟩
  card_eq _ := rfl

theorem exists_optimal_weighted (cls : V → Fin r)
    (hc : (queryGraph (weightedProblem G isTrueTwin F base factor cls)).Connected) :
    ∃ t, IsOptimalPlan (weightedProblem G isTrueTwin F base factor cls) t ∧
      COut (weightedProblem G isTrueTwin F base factor cls) t =
        D (weightedLayout G isTrueTwin F base factor cls) (countVec cls univ) :=
  exists_optimal (weightedLayout G isTrueTwin F base factor cls) hc

end JoinOrder.WeightedTwin

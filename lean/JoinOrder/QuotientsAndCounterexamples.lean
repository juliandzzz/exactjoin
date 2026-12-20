import JoinOrder.WeightedTwin
import JoinOrder.TwinIFF
import JoinOrder.SymmetricSpider

/-!
# Symmetry quotients and their compatibility boundaries

We distinguish invariance of the labelled instance from mere equality of
support prices. Product histograms preserve prices and permit realization
of every recursive cut. For non-invariant quotients we instead keep a
derivation relation with independent choices of representatives, and certify
the physical and relaxed optima separately.
-/

namespace JoinOrder.QuotientsAndCounterexamples

open Finset

/-! ## Structural and label-preserving twin partitions -/

namespace TwinPartition

open WeightedTwin QueryGraph

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {r : ℕ} {α : Type*}

/-- Compare rows only outside the two vertices: their mutual edge is fixed by the swap. -/
def SameOutside (l : V → V → α) (x y : V) : Prop :=
  ∀ z, x ≠ z → y ≠ z → l x z = l y z

private theorem rows_equivalence {l : V → V → α} (hs : ∀ x y, l x y = l y x) :
    Equivalence (SameOutside l) := by
  refine ⟨fun _ _ _ _ => rfl, fun h z hx hy => (h z hy hx).symm, ?_⟩
  intro x y z hxy hyz w hx hz
  by_cases hw : y = w
  · subst w
    by_cases h : x = z
    · rw [h]
    rw [hs x y, hyz x hx.symm (Ne.symm h), hs z x, hxy z h hz.symm, hs y z]
  exact (hxy w hx hw).trans (hyz w hw hz)

/-- Both endpoints may change, even within a single class. -/
private theorem rows_congr {l : V → V → α} (hs : ∀ x y, l x y = l y x)
    {x y u v : V} (hx : SameOutside l x u) (hy : SameOutside l y v)
    (hxy : x ≠ y) (huv : u ≠ v) : l x y = l u v := by
  by_cases h : x = v
  · subst v
    by_cases e : y = u
    · rw [e, hs]
    rw [hx y hxy (Ne.symm e), hs u y, hy u e huv.symm, hs x u]
  rw [hs x y, hy x hxy.symm (Ne.symm h), hs v x, hx v h huv]

def Structural (G : SimpleGraph V) : Setoid V where
  r := SameOutside G.Adj
  iseqv := rows_equivalence fun x y => propext (G.adj_comm x y)

theorem structural_iff {x y : V} :
    Structural G x y ↔ ∀ z, x ≠ z → y ≠ z → (G.Adj x z ↔ G.Adj y z) :=
  ⟨fun h z hx hy => Iff.of_eq (h z hx hy), fun h z hx hy => propext (h z hx hy)⟩

theorem structural_iff_neighborhoods {x y : V} :
    Structural G x y ↔ G.neighborSet x = G.neighborSet y ∨
      insert x (G.neighborSet x) = insert y (G.neighborSet y) := by
  rw [structural_iff]
  constructor
  · intro h
    by_cases a : G.Adj x y
    · right
      ext z
      by_cases hx : x = z
      · subst z; simp [a.symm]
      by_cases hy : y = z
      · subst z; simp [a]
      simp [Ne.symm hx, Ne.symm hy, h z hx hy]
    · left
      ext z
      by_cases hx : x = z
      · subst z; simp [G.adj_comm y x, a]
      by_cases hy : y = z
      · subst z; simp [a]
      exact h z hx hy
  · rintro (he | he) z hx hy
    · exact Set.ext_iff.mp he z
    · simpa [Ne.symm hx, Ne.symm hy] using Set.ext_iff.mp he z

variable [DecidableEq V]

private theorem swap_related (s : Setoid V) {x y : V} (h : s x y) (a : V) :
    s (Equiv.swap x y a) a := by
  rw [Equiv.swap_apply_def]
  split
  · subst a; exact s.symm h
  split
  · subst a; exact h
  exact s.refl a

theorem structural_iff_swap (x y : V) :
    Structural G x y ↔ ∀ a b, G.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔ G.Adj a b := by
  constructor
  · intro h a b
    by_cases hab : a = b
    · subst b; simp
    exact Iff.of_eq (rows_congr (fun i j => propext (G.adj_comm i j))
      (swap_related (Structural G) h a) (swap_related (Structural G) h b)
      ((Equiv.swap x y).injective.ne hab) hab)
  · intro h
    refine structural_iff.mpr fun z hx hy => ?_
    simpa [Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm] using (h x z).symm

variable [Fintype V] (p : TwinIFF.Weights G)

/-- An absent edge is distinct from an edge of weight one. -/
def label (x y : V) : Option Rat := by
  classical exact if G.Adj x y then some (p.factor {x, y}) else none

private theorem label_symm (x y : V) : label p x y = label p y x := by
  classical simp only [label, G.adj_comm x y, pair_comm x y]

def Weighted : Setoid V where
  r x y := p.base x = p.base y ∧ SameOutside (label p) x y
  iseqv := by
    have h := rows_equivalence (label_symm p)
    exact ⟨fun x => ⟨rfl, h.refl x⟩, fun hxy => ⟨hxy.1.symm, h.symm hxy.2⟩,
      fun hxy hyz => ⟨hxy.1.trans hyz.1, h.trans hxy.2 hyz.2⟩⟩

theorem weighted_iff {x y : V} :
    Weighted p x y ↔ p.base x = p.base y ∧ Structural G x y ∧
      ∀ z, x ≠ z → y ≠ z → G.Adj x z → p.factor {x, z} = p.factor {y, z} := by
  classical
  refine ⟨fun h => ⟨h.1, structural_iff.mpr ?_, ?_⟩, ?_⟩
  · intro z hx hy
    have he := h.2 z hx hy
    by_cases a : G.Adj x z <;> by_cases b : G.Adj y z <;> simp_all [label]
  · intro z hx hy a
    have he := h.2 z hx hy
    by_cases b : G.Adj y z <;> simp_all [label]
  · rintro ⟨hb, hs, hf⟩
    refine ⟨hb, fun z hx hy => ?_⟩
    rw [label, label, ← structural_iff.mp hs z hx hy]
    split
    · exact congrArg some (hf z hx hy ‹_›)
    · rfl

theorem weighted_le_structural : Weighted p ≤ Structural G :=
  fun _ _ h => ((weighted_iff p).mp h).2.1

theorem weighted_iff_swap (x y : V) :
    Weighted p x y ↔ (∀ a, p.base (Equiv.swap x y a) = p.base a) ∧
      ∀ a b, label p (Equiv.swap x y a) (Equiv.swap x y b) = label p a b := by
  constructor
  · intro h
    have hswap := swap_related (Weighted p) h
    refine ⟨fun a => (hswap a).1, fun a b => ?_⟩
    by_cases hab : a = b
    · subst b; simp [label]
    exact rows_congr (label_symm p) (hswap a).2 (hswap b).2
      ((Equiv.swap x y).injective.ne hab) hab
  · rintro ⟨hb, hl⟩
    refine ⟨by simpa using (hb x).symm, fun z hx hy => ?_⟩
    simpa [Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm] using (hl x z).symm

/-- A bare layout records adjacency and charges, not bases or selectivities. -/
def Preserves (d : Layout (TwinIFF.physical p) r) : Prop :=
  ∃ (b : Fin r → Rat) (f : Finset (Fin r) → Rat),
    (∀ x, p.base x = b (d.cls x)) ∧
    ∀ x y, G.Adj x y → p.factor {x, y} = f {d.cls x, d.cls y}

private theorem adj_iff {q : Finset V → Rat} (d : Layout (TwinIFF.skeleton G q) r)
    {x y : V} (hne : x ≠ y) : G.Adj x y ↔ Linked d.graph d.isTrueTwin (d.cls x) (d.cls y) :=
  Iff.trans ⟨Or.inl, fun h => h.elim id SimpleGraph.Adj.symm⟩ (d.adj_iff hne)

theorem layout_structural (d : Layout (TwinIFF.physical p) r) : Setoid.ker d.cls ≤ Structural G := by
  intro x y he
  change d.cls x = d.cls y at he
  exact structural_iff.mpr fun z hx hy => by rw [adj_iff d hx, adj_iff d hy, he]

theorem preserves_weighted {d : Layout (TwinIFF.physical p) r} (hd : Preserves p d) :
    Setoid.ker d.cls ≤ Weighted p := by
  obtain ⟨b, f, hb, hf⟩ := hd
  intro x y he
  have hs := layout_structural p d he
  change d.cls x = d.cls y at he
  refine (weighted_iff p).mpr ⟨by rw [hb, hb, he], hs, fun z hx hy a => ?_⟩
  rw [hf x z a, hf y z ((structural_iff.mp hs z hx hy).mp a), he]

private theorem pair_eq {X : Type*} [DecidableEq X] {x y z w : X}
    (h : ({x, y} : Finset X) = {z, w}) : x = z ∧ y = w ∨ x = w ∧ y = z := by
  apply Set.pair_eq_pair_iff.mp
  simpa using congrArg (fun s : Finset X => (s : Set X)) h

variable {p} {c : V → Fin r}

private theorem factors (hc : Setoid.ker c ≤ Weighted p) :
    ∃ (b : Fin r → Rat) (f : Finset (Fin r) → Rat),
      (∀ i, 0 ≤ b i) ∧ (∀ e, 0 ≤ f e) ∧
      (∀ x, p.base x = b (c x)) ∧ ∀ x y, G.Adj x y → p.factor {x, y} = f {c x, c y} := by
  have hb : Function.FactorsThrough p.base c := fun _ _ he => (hc he).1
  obtain ⟨b, hb⟩ := (Function.factorsThrough_iff p.base).mp hb
  let col := fun e : ↥(TwinIFF.edges G) => e.val.image c
  let val := fun e : ↥(TwinIFF.edges G) => p.factor e.val
  have hf : Function.FactorsThrough val col := by
    rintro ⟨e, he⟩ ⟨d, hd⟩ h
    obtain ⟨x, y, a, rfl⟩ := TwinIFF.mem_edges.mp he
    obtain ⟨u, v, b, rfl⟩ := TwinIFF.mem_edges.mp hd
    simp only [col, image_insert, image_singleton] at h
    have eq {i j : V} (aij : G.Adj i j) (hi : c x = c i) (hj : c y = c j) :
        p.factor {x, y} = p.factor {i, j} := by
      have hl := rows_congr (label_symm p) (hc hi).2 (hc hj).2 a.ne aij.ne
      simpa [label, a, aij] using hl
    rcases pair_eq h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact eq b hi hj
    · exact (eq b.symm hi hj).trans (congrArg p.factor (pair_comm _ _))
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff val).mp hf
  refine ⟨fun i => max 0 (b i), fun e => max 0 (f e), fun _ => le_max_left _ _,
    fun _ => le_max_left _ _, fun x => ?_, fun x y a => ?_⟩
  · have h : p.base x = b (c x) := congrFun hb x
    simp only [← h, max_eq_right (p.hb x)]
  · have he : ({x, y} : Finset V) ∈ TwinIFF.edges G := TwinIFF.mem_edges.mpr ⟨x, y, a, rfl⟩
    have h : p.factor {x, y} = f {c x, c y} := by simpa [col, val] using congrFun hf ⟨_, he⟩
    simp only [← h, max_eq_right (p.hf _ he)]

/-- The fiber of an unordered edge under the unordered pair of its classes. -/
private def block (G : SimpleGraph V) (c : V → Fin r) (S : Finset V) (i j : Fin r) :=
  (edgesIn (TwinIFF.edges G) S).filter fun e => e.image c = {i, j}

private theorem mem_block {S e : Finset V} {i j : Fin r}
    (full : ∀ ⦃x y⦄, x ≠ y → c x = i → c y = j → G.Adj x y) :
    e ∈ block G c S i j ↔
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x = i ∧ c y = j ∧ e = {x, y} := by
  constructor
  · intro h
    obtain ⟨he, hcol⟩ := mem_filter.mp h
    obtain ⟨hedge, hsub⟩ := mem_filter.mp he
    obtain ⟨x, y, a, rfl⟩ := TwinIFF.mem_edges.mp hedge
    have hx : x ∈ S := hsub (by simp)
    have hy : y ∈ S := hsub (by simp)
    rw [image_insert, image_singleton] at hcol
    rcases pair_eq hcol with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact ⟨x, hx, y, hy, a.ne, hi, hj, rfl⟩
    · exact ⟨y, hy, x, hx, a.ne.symm, hi, hj, pair_comm x y⟩
  · rintro ⟨x, hx, y, hy, hxy, hi, hj, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨TwinIFF.mem_edges.mpr ⟨x, y, full hxy hi hj, rfl⟩,
      insert_subset hx (singleton_subset_iff.mpr hy)⟩, by simp [hi, hj]⟩

private theorem block_card (S : Finset V) {i j : Fin r}
    (full : ∀ ⦃x y⦄, x ≠ y → c x = i → c y = j → G.Adj x y) :
    (block G c S i j).card = if i = j then (countVec c S i).choose 2
      else countVec c S i * countVec c S j := by
  split
  · subst j
    have h : block G c S i i = (S.filter fun x => c x = i).powersetCard 2 := by
      ext e
      rw [mem_block full, mem_powersetCard, card_eq_two]
      constructor
      · rintro ⟨x, hx, y, hy, hxy, hi, hj, rfl⟩
        exact ⟨insert_subset (mem_filter.mpr ⟨hx, hi⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, hj⟩)), x, y, hxy, rfl⟩
      · rintro ⟨hsub, x, y, hxy, rfl⟩
        obtain ⟨hx, hi⟩ := mem_filter.mp (hsub (show x ∈ ({x, y} : Finset V) by simp))
        obtain ⟨hy, hj⟩ := mem_filter.mp (hsub (show y ∈ ({x, y} : Finset V) by simp))
        exact ⟨x, hx, y, hy, hxy, hi, hj, rfl⟩
    rw [h, card_powersetCard]; rfl
  · rename_i hij
    unfold countVec
    rw [← card_product]
    symm
    apply card_bij (fun xy _ => {xy.1, xy.2})
    · rintro ⟨x, y⟩ h
      obtain ⟨hx, hy⟩ := mem_product.mp h
      obtain ⟨hx, hi⟩ := mem_filter.mp hx
      obtain ⟨hy, hj⟩ := mem_filter.mp hy
      exact (mem_block full).mpr ⟨x, hx, y, hy,
        fun he => hij (hi.symm.trans ((congrArg c he).trans hj)), hi, hj, rfl⟩
    · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv he
      rcases pair_eq he with ⟨h, k⟩ | ⟨h, _⟩
      · exact Prod.ext h k
      · have hi : c x = i := (mem_filter.mp (mem_product.mp hxy).1).2
        have hj : c v = j := (mem_filter.mp (mem_product.mp huv).2).2
        exact (hij (hi.symm.trans ((congrArg c h).trans hj))).elim
    · intro e he
      obtain ⟨x, hx, y, hy, _, hi, hj, rfl⟩ := (mem_block full).mp he
      exact ⟨(x, y), mem_product.mpr ⟨mem_filter.mpr ⟨hx, hi⟩, mem_filter.mpr ⟨hy, hj⟩⟩, rfl⟩

private def columns (H : SimpleGraph (Fin r)) (T : Fin r → Bool) (i : Fin r) : Finset (Fin r) := by
  classical
  let upper := univ.filter (fun j => i < j ∧ H.Adj i j)
  exact if T i then insert i upper else upper

private theorem mem_columns {H : SimpleGraph (Fin r)} {T : Fin r → Bool} {i j : Fin r} :
    j ∈ columns H T i ↔ i ≤ j ∧ Linked H T i j := by
  classical
  rcases lt_trichotomy i j with hij | rfl | hij
  · cases h : T i <;> simp [columns, Linked, h, hij, hij.le, hij.ne, hij.ne.symm]
  · cases h : T i <;> simp [columns, Linked, h]
  · cases h : T i <;> simp [columns, h, hij.not_ge, hij.not_gt, hij.ne]

variable {H : SimpleGraph (Fin r)} {T : Fin r → Bool}

private theorem edge_product (S : Finset V)
    (ha : ∀ ⦃x y⦄, x ≠ y → (G.Adj x y ↔ Linked H T (c x) (c y)))
    {f : Finset (Fin r) → Rat} (hf : ∀ x y, G.Adj x y → p.factor {x, y} = f {c x, c y}) :
    (∏ e ∈ edgesIn (TwinIFF.edges G) S, p.factor e) =
      ∏ i, ∏ j ∈ columns H T i, f {i, j} ^
        (if i = j then (countVec c S i).choose 2 else countVec c S i * countVec c S j) := by
  let idx := univ.sigma (columns H T)
  let key := fun t : Σ _ : Fin r, Fin r => ({t.1, t.2} : Finset (Fin r))
  have inj : Set.InjOn key ↑idx := by
    rintro ⟨i, j⟩ hij ⟨u, v⟩ huv he
    have h : i ≤ j := (mem_columns.mp (mem_sigma.mp hij).2).1
    have k : u ≤ v := (mem_columns.mp (mem_sigma.mp huv).2).1
    change ({i, j} : Finset (Fin r)) = {u, v} at he
    rcases pair_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [le_antisymm h k]
  have hmap : ∀ e ∈ edgesIn (TwinIFF.edges G) S, e.image c ∈ idx.image key := by
    intro e he
    obtain ⟨x, y, a, rfl⟩ := TwinIFF.mem_edges.mp (mem_filter.mp he).1
    rw [image_insert, image_singleton]
    rcases le_total (c x) (c y) with h | h
    · exact mem_image.mpr ⟨⟨c x, c y⟩, mem_sigma.mpr ⟨mem_univ _,
        mem_columns.mpr ⟨h, (ha a.ne).mp a⟩⟩, rfl⟩
    · exact mem_image.mpr ⟨⟨c y, c x⟩, mem_sigma.mpr ⟨mem_univ _,
        mem_columns.mpr ⟨h, (ha a.symm.ne).mp a.symm⟩⟩, pair_comm _ _⟩
  rw [← prod_fiberwise_of_maps_to (g := fun e => e.image c) hmap p.factor, prod_image inj,
    prod_sigma]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj_col => ?_
  have full : ∀ ⦃x y⦄, x ≠ y → c x = i → c y = j → G.Adj x y := by
    intro x y hxy hi hj
    apply (ha hxy).mpr
    rw [hi, hj]
    exact (mem_columns.mp hj_col).2
  rw [← block_card S full]
  apply prod_eq_pow_card
  intro e he
  obtain ⟨x, _, y, _, hxy, hi, hj, rfl⟩ := (mem_block full).mp he
  rw [hf x y (full hxy hi hj), hi, hj]

/-- The factorized charge on the original instance, with no division or floor restriction. -/
theorem charge_eq_weightedCost
    (ha : ∀ ⦃x y⦄, x ≠ y → (G.Adj x y ↔ Linked H T (c x) (c y)))
    {b : Fin r → Rat} {f : Finset (Fin r) → Rat} (hb : ∀ x, p.base x = b (c x))
    (hf : ∀ x y, G.Adj x y → p.factor {x, y} = f {c x, c y}) (S : Finset V) :
    (TwinIFF.physical p).card S =
      weightedCost H T p.floor b (fun i j => f {i, j}) (countVec c S) := by
  classical
  have hv : (∏ x ∈ S, p.base x) = ∏ i, b i ^ countVec c S i := by
    rw [← prod_fiberwise S c p.base]
    refine prod_congr rfl fun i _ => prod_eq_pow_card fun x hx => ?_
    rw [hb, (mem_filter.mp hx).2]
  change max p.floor (TwinIFF.raw p S) = _
  rw [TwinIFF.raw, hv, edge_product S ha hf, ← prod_mul_distrib, weightedCost]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  let upper := univ.filter (fun j => i < j ∧ H.Adj i j)
  have hupper : i ∉ upper := by simp [upper]
  have he : (∏ j ∈ upper, f {i, j} ^
      (if i = j then (countVec c S i).choose 2 else countVec c S i * countVec c S j)) =
      ∏ j ∈ upper, f {i, j} ^ (countVec c S i * countVec c S j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (mem_filter.mp hj).2.1.ne]
  dsimp [upper] at hupper he
  cases ht : T i <;> simp only [columns, ht, Bool.false_eq_true, ite_false, ite_true,
    eq_self, prod_insert hupper, he, mul_one, mul_assoc]

/-- Any refinement of the weighted classes realizes the supplied, unmodified problem. -/
theorem exists_weightedLayout (hc : Setoid.ker c ≤ Weighted p) :
    ∃ (d : Layout (TwinIFF.physical p) r) (b : Fin r → Rat) (f : Finset (Fin r) → Rat),
      d.cls = c ∧ (∀ i, 0 ≤ b i) ∧ (∀ e, 0 ≤ f e) ∧ (∀ x, p.base x = b (c x)) ∧
      (∀ x y, G.Adj x y → p.factor {x, y} = f {c x, c y}) ∧
      d.charge = weightedCost d.graph d.isTrueTwin p.floor b (fun i j => f {i, j}) ∧
      TwinIFF.physical p = weightedProblem d.graph d.isTrueTwin p.floor b (fun i j => f {i, j}) c := by
  have ht : TwinIFF.Twins G c := fun x y z he hx hy =>
    structural_iff.mp (weighted_le_structural p (hc he)) z hx hy
  obtain ⟨b, f, hbn, hfn, hb, hf⟩ := factors hc
  let d := TwinIFF.layout ht (TwinIFF.charge p)
  let w := weightedLayout d.graph d.isTrueTwin p.floor b (fun i j => f {i, j}) c
  have ha : ∀ ⦃x y⦄, x ≠ y → (G.Adj x y ↔ Linked d.graph d.isTrueTwin (c x) (c y)) :=
    fun _ _ h => adj_iff d h
  refine ⟨{ cls := w.cls, graph := w.graph, isTrueTwin := w.isTrueTwin, charge := w.charge,
            adj_iff := d.adj_iff, card_eq := charge_eq_weightedCost ha hb hf },
    b, f, rfl, hbn, hfn, hb, hf, rfl, ?_⟩
  refine congrArg₂ Problem.mk ?_ (funext (charge_eq_weightedCost ha hb hf))
  exact funext fun x => funext fun y => propext
    ⟨fun a => ⟨a.ne, (ha a.ne).mp a⟩, fun h => (ha h.1).mpr h.2⟩

theorem weighted_iff_layout :
    (∃ d : Layout (TwinIFF.physical p) r, d.cls = c ∧ Preserves p d) ↔
    Setoid.ker c ≤ Weighted p := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    exact preserves_weighted p hd
  · intro hc
    obtain ⟨d, b, f, he, _, _, hb, hf, _⟩ := exists_weightedLayout hc
    exact ⟨d, he, b, f, he.symm ▸ hb, he.symm ▸ hf⟩

omit [Fintype V] [DecidableEq V] in
theorem structural_iff_twins : TwinIFF.Twins G c ↔ Setoid.ker c ≤ Structural G :=
  ⟨fun h _ _ he => structural_iff.mpr fun _ => h he,
   fun h _ _ z he => structural_iff.mp (h he) z⟩

omit [DecidableEq V] in
private theorem quotient_classes (s : Setoid V) :
    ∃ (n : ℕ) (q : V → Fin n), Function.Surjective q ∧ Setoid.ker q = s := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  exact ⟨n, e ∘ Quotient.mk s, e.surjective.comp Quotient.mk_surjective,
    Setoid.ext fun _ _ => e.injective.eq_iff.trans Quotient.eq⟩

omit [DecidableEq V] in
/-- Partitions are kernels: uniqueness ignores the names of classes. -/
theorem structural_greatest (G : SimpleGraph V) :
    IsGreatest {s : Setoid V | ∃ (n : ℕ) (q : V → Fin n),
      Function.Surjective q ∧ Setoid.ker q = s ∧ TwinIFF.Twins G q} (Structural G) := by
  obtain ⟨n, q, hq, he⟩ := quotient_classes (Structural G)
  refine ⟨⟨n, q, hq, he, structural_iff_twins.mpr he.le⟩, ?_⟩
  rintro _ ⟨_, _, _, rfl, ht⟩
  exact structural_iff_twins.mp ht

/-- The weighted quotient is the unique coarsest partition realized by a layout
preserving the original labels, even if the floor masks their differences. -/
theorem weighted_greatest (p : TwinIFF.Weights G) :
    IsGreatest {s : Setoid V | ∃ (n : ℕ) (d : Layout (TwinIFF.physical p) n),
      Function.Surjective d.cls ∧ Setoid.ker d.cls = s ∧ Preserves p d} (Weighted p) := by
  obtain ⟨n, q, hq, he⟩ := quotient_classes (Weighted p)
  obtain ⟨d, hcls, hd⟩ := weighted_iff_layout.mpr he.le
  refine ⟨⟨n, d, hcls.symm ▸ hq, by rw [hcls, he], hd⟩, ?_⟩
  rintro _ ⟨_, d, _, rfl, hd⟩
  exact preserves_weighted p hd

/-- A bare `Layout` need not preserve labels when charges are masked by a floor.
Its own maximal relation compares the complete support-price table instead. -/
def Semantic (p : Problem V) : Setoid V where
  r x y := Structural (queryGraph p) x y ∧
    ∀ S : Finset V, x ∉ S → y ∉ S → p.card (insert x S) = p.card (insert y S)
  iseqv := by
    let s := Structural (queryGraph p)
    refine ⟨fun x => ⟨s.refl x, fun _ _ _ => rfl⟩,
      fun h => ⟨s.symm h.1, fun S hx hy => (h.2 S hy hx).symm⟩, ?_⟩
    intro x y z hxy hyz
    refine ⟨s.trans hxy.1 hyz.1, fun S hx hz => ?_⟩
    by_cases h : x = z
    · rw [h]
    by_cases hy : y ∈ S
    · have hxy' : x ≠ y := by aesop
      have hyz' : z ≠ y := by aesop
      have ha := hyz.2 (insert x (S.erase y)) (by simp [Ne.symm hxy'])
        (by simp [Ne.symm h, hz])
      have hb := hxy.2 (insert z (S.erase y)) (by simp [h, hx]) (by simp [Ne.symm hyz'])
      rw [insert_comm y x, insert_erase hy, insert_comm z x] at ha
      rw [insert_comm y z, insert_erase hy] at hb
      exact ha.trans hb
    exact (hxy.2 S hx hy).trans (hyz.2 S hy hz)

omit [Fintype V] in
private theorem same_counts {S : Finset V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (h : c x = c y) :
    countVec c (insert x S) = countVec c (insert y S) := by
  funext i
  by_cases e : c y = i <;> simp [countVec, filter_insert, h, e, hx, hy]

theorem layout_semantic {p : Problem V} (d : Layout p r) : Setoid.ker d.cls ≤ Semantic p := by
  intro x y h
  change d.cls x = d.cls y at h
  refine ⟨structural_iff.mpr (fun z hx hy => ?_), fun S hx hy => ?_⟩
  · simp only [queryGraph, and_iff_right hx, and_iff_right hy, d.adj_iff hx, d.adj_iff hy, h]
  · rw [d.card_eq, d.card_eq, same_counts hx hy h]

private theorem congr_card {p : Problem V} (hc : Setoid.ker c ≤ Semantic p)
    (A B : Finset V) (he : countVec c A = countVec c B) : p.card A = p.card B := by
  by_cases h : A ⊆ B
  · exact congrArg p.card (eq_of_subset_of_card_le h (by
      rw [← total_countVec c, ← total_countVec c A, he]))
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.mp h
  let P := fun i => c i = c x
  have diff : ¬ B.filter P ⊆ A.filter P := by
    intro hsub
    have e : B.filter P = A.filter P := eq_of_subset_of_card_le hsub (congrFun he (c x)).le
    have hx' : x ∈ A.filter P := mem_filter.mpr ⟨hx, rfl⟩
    exact hxb (mem_filter.mp (e.symm ▸ hx' : x ∈ B.filter P)).1
  obtain ⟨y, hy, hya⟩ := Set.not_subset.mp diff
  obtain ⟨hyb, hyc⟩ := mem_filter.mp hy
  have hyA : y ∉ A := fun m => hya (mem_filter.mpr ⟨m, hyc⟩)
  have hn : y ∉ A.erase x := fun m => hyA (mem_erase.mp m).2
  have hh := same_counts (notMem_erase x A) hn (show c x = c y from hyc.symm)
  have hs := (hc (show c x = c y from hyc.symm)).2 (A.erase x) (notMem_erase _ _) hn
  rw [insert_erase hx] at hh hs
  exact hs.trans (congr_card hc (insert y (A.erase x)) B (hh.symm.trans he))
termination_by (A \ B).card
decreasing_by
  rw [insert_sdiff_of_mem _ hyb, erase_sdiff_comm]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hx, hxb⟩)

theorem layout_greatest (p : Problem V) :
    IsGreatest {s : Setoid V | ∃ (n : ℕ) (d : Layout p n),
      Function.Surjective d.cls ∧ Setoid.ker d.cls = s} (Semantic p) := by
  obtain ⟨n, q, hq, he⟩ := quotient_classes (Semantic p)
  have ht : TwinIFF.Twins (queryGraph p) q := structural_iff_twins.mpr fun _ _ h => (he.le h).1
  let d := TwinIFF.layout ht p.card
  have hcard (S : Finset V) : p.card S = TwinIFF.price q p.card (countVec q S) := by
    obtain ⟨T, ht, hm⟩ := TwinIFF.price_attained q p.card S
    exact (congr_card he.le S T ht.symm).trans hm
  have ha : ∀ ⦃x y⦄, x ≠ y → (CrossAdj p x y ↔ Linked d.graph d.isTrueTwin (q x) (q y)) := by
    intro x y hxy
    exact (show CrossAdj p x y ↔ (queryGraph p).Adj x y from (and_iff_right hxy).symm).trans
      (adj_iff d hxy)
  refine ⟨⟨n, ⟨q, d.graph, d.isTrueTwin, TwinIFF.price q p.card, @ha, hcard⟩, hq, he⟩, ?_⟩
  rintro _ ⟨_, d, _, rfl⟩
  exact layout_semantic d

theorem weighted_le_semantic (p : TwinIFF.Weights G) : Weighted p ≤ Semantic (TwinIFF.physical p) := by
  obtain ⟨_, d, _, he, _⟩ := (weighted_greatest p).1
  exact he.ge.trans (layout_semantic d)

end

end TwinPartition

/-! ## Product-histogram dynamic programming on typed spiders -/

namespace MultiTypeSpider

open SymmetricSpider (Boundary CenterHist PrefixCut IntervalCut best histogram_pos histogram_update
  mass_move_lt sum_move sum_histogram move I I_le I_singleton prefixFactor intervalCharge)

variable {c : ℕ} {k ℓ : Fin c → ℕ}

/-- `none` is the common center; each other vertex has a type, leg and zero-based depth. -/
abbrev Vertex (k ℓ : Fin c → ℕ) := Option (Σ q, Fin (k q) × Fin (ℓ q))
abbrev Lengths (k ℓ : Fin c → ℕ) := ∀ q, SymmetricSpider.Lengths (k q) (ℓ q)
abbrev Histograms (k ℓ : Fin c → ℕ) := ∀ q, CenterHist (k q) (ℓ q)

structure Spider (k ℓ : Fin c → ℕ) where
  centerBase : Rat
  legBase : ∀ q, Fin (ℓ q) → Rat
  legEdge : ∀ q, Fin (ℓ q) → Rat
  floor : Rat
  center_nonneg : 0 ≤ centerBase
  base_nonneg : ∀ q d, 0 ≤ legBase q d
  edge_nonneg : ∀ q d, 0 ≤ legEdge q d
  floor_nonneg : 0 ≤ floor

/-- The interval table `I` for each type uses the same floor as the whole spider. -/
def Spider.weights (w : Spider k ℓ) (q : Fin c) : SymmetricSpider.Spider (k q) (ℓ q) :=
  ⟨w.centerBase, w.legBase q, w.legEdge q, w.floor, w.center_nonneg,
    w.base_nonneg q, w.edge_nonneg q⟩

def point (q : Fin c) (i : Fin (k q)) (d : Fin (ℓ q)) : Vertex k ℓ := some ⟨q, i, d⟩

def parent (q : Fin c) (i : Fin (k q)) (d : Fin (ℓ q)) : Vertex k ℓ :=
  if d.val = 0 then none else point q i ⟨d.val - 1, by omega⟩

/-- Each incoming edge contributes just when both endpoints are selected. -/
def spiderProblem (w : Spider k ℓ) : Problem (Vertex k ℓ) where
  Adj x y := ∃ q i d, x = parent q i d ∧ y = point q i d
  card S := max w.floor ((if none ∈ S then w.centerBase else 1) *
    ∏ q, ∏ i : Fin (k q), ∏ d : Fin (ℓ q), if point q i d ∈ S then
      w.legBase q d * (if parent q i d ∈ S then w.legEdge q d else 1) else 1)

theorem card_nonneg (w : Spider k ℓ) (S : Finset (Vertex k ℓ)) :
    0 ≤ (spiderProblem w).card S := le_max_of_le_left w.floor_nonneg

/-- Half-open interval `[a,b)` in zero-based depths, i.e. depths `a+1,…,b` in the paper. -/
def segment (q : Fin c) (i : Fin (k q)) (a b : Boundary (ℓ q)) : Finset (Vertex k ℓ) :=
  (univ.filter fun d : Fin (ℓ q) => a.val ≤ d.val ∧ d.val < b.val).image (point q i)

def central (f : Lengths k ℓ) : Finset (Vertex k ℓ) :=
  univ.filter fun v => (match v with
    | none => true
    | some ⟨q, i, d⟩ => decide (d.val < (f q i).val)) = true

@[simp] theorem center_notMem_segment (q : Fin c) (i : Fin (k q)) (a b : Boundary (ℓ q)) :
    none ∉ segment q i a b := by simp [segment, point]

@[simp] theorem mem_segment {q : Fin c} {r i : Fin (k q)} {a b : Boundary (ℓ q)} {d : Fin (ℓ q)} :
    point q r d ∈ segment q i a b ↔ r = i ∧ a.val ≤ d.val ∧ d.val < b.val := by
  simp [segment, point, and_assoc, and_left_comm, eq_comm]

private theorem type_of_mem_segment {p q : Fin c} {r : Fin (k p)} {i : Fin (k q)}
    {a b : Boundary (ℓ q)} {d : Fin (ℓ p)} (h : point p r d ∈ segment q i a b) : p = q := by
  obtain ⟨e, _, he⟩ := mem_image.mp h
  exact (Sigma.mk.inj (Option.some.inj he)).1.symm

@[simp] theorem center_mem_central (f : Lengths k ℓ) : none ∈ central f := by
  simp [central]

@[simp] theorem mem_central {q : Fin c} {i : Fin (k q)} {f : Lengths k ℓ} {d : Fin (ℓ q)} :
    point q i d ∈ central f ↔ d.val < (f q i).val := by simp [central, point]

private theorem parent_mem_central {q : Fin c} {i : Fin (k q)} {d : Fin (ℓ q)} {f : Lengths k ℓ} :
    parent q i d ∈ central f ↔ d.val ≤ (f q i).val := by
  unfold parent
  split <;> simp <;> omega

private theorem parent_mem_segment {q : Fin c} {i r : Fin (k q)} {d : Fin (ℓ q)}
    {a b : Boundary (ℓ q)} :
    parent q i d ∈ segment q r a b ↔ i = r ∧ a.val < d.val ∧ d.val ≤ b.val := by
  unfold parent
  split
  · simp [*]
  · simp only [mem_segment]
    exact and_congr_right fun _ => by omega

private theorem type_of_parent_mem {p q : Fin c} {r : Fin (k p)} {i : Fin (k q)}
    {a b : Boundary (ℓ q)} {d : Fin (ℓ p)} (h : parent p r d ∈ segment q i a b) : p = q := by
  unfold parent at h
  split at h
  · exact (center_notMem_segment _ _ _ _ h).elim
  · exact type_of_mem_segment h

/-- Orbits under independent permutations of the legs in each type. -/
def histogram (f : Lengths k ℓ) : Histograms k ℓ := fun q =>
  ⟨SymmetricSpider.histogram (f q), sum_histogram _⟩

theorem histogram_eq_iff_perm (f g : Lengths k ℓ) :
    histogram f = histogram g ↔
      ∀ q, ∃ σ : Equiv.Perm (Fin (k q)), ∀ i, g q (σ i) = f q i := by
  rw [funext_iff]
  simp only [Subtype.ext_iff, histogram, SymmetricSpider.histogram_eq_iff_perm]

theorem exists_histogram (h : Histograms k ℓ) : ∃ f : Lengths k ℓ, histogram f = h := by
  choose f hf using fun q => SymmetricSpider.exists_histogram (h q)
  exact ⟨f, funext fun q => Subtype.ext (hf q)⟩

def centerCharge (w : Spider k ℓ) (h : Histograms k ℓ) : Rat :=
  max w.floor (w.centerBase * ∏ q, ∏ t, prefixFactor (w.weights q) t ^ (h q).val t)

theorem card_segment (w : Spider k ℓ) (q : Fin c) (i : Fin (k q)) (a b : Boundary (ℓ q)) :
    (spiderProblem w).card (segment q i a b) = intervalCharge (w.weights q) a b := by
  simp only [spiderProblem, center_notMem_segment, ite_false, one_mul, intervalCharge,
    Spider.weights]
  rw [prod_eq_single q]
  · rw [prod_eq_single i]
    · congr 1
      refine prod_congr rfl fun d _ => ?_
      simp only [mem_segment, parent_mem_segment, true_and]
      split_ifs <;> first | rfl | omega
    · intro r _ hr
      simp [hr]
    · simp
  · intro p _ hp
    refine prod_eq_one fun r _ => prod_eq_one fun d _ => ite_eq_right ?_
    exact fun h => hp (type_of_mem_segment h)
  · simp

theorem card_central (w : Spider k ℓ) (f : Lengths k ℓ) :
    (spiderProblem w).card (central f) = centerCharge w (histogram f) := by
  have hf (q : Fin c) : (∏ t, prefixFactor (w.weights q) t ^ (histogram f q).val t) =
      ∏ i, prefixFactor (w.weights q) (f q i) :=
    prod_fiber_powers univ (f q) _ _ (fun _ _ => rfl)
  simp only [spiderProblem, centerCharge, hf, center_mem_central, ite_true]
  congr 2
  refine prod_congr rfl fun q _ => prod_congr rfl fun i _ => prod_congr rfl fun d _ => ?_
  simp only [mem_central, parent_mem_central, Spider.weights]
  split_ifs <;> first | rfl | omega

/-! ### Product-histogram recurrence -/

/-- A cut chooses only a type, an occupied prefix length and a shorter boundary. -/
abbrev Cut (h : Histograms k ℓ) := Σ q, PrefixCut (h q).val

def shift (h : Histograms k ℓ) (u : Cut h) : Histograms k ℓ :=
  Function.update h u.1 ⟨move (h u.1).val u.2.val.1 u.2.val.2,
    sum_move (h u.1) u.2.property.2 u.2.val.1⟩

def mass (h : Histograms k ℓ) : ℕ := ∑ q, SymmetricSpider.mass (h q).val

theorem mass_shift_lt (h : Histograms k ℓ) (u : Cut h) : mass (shift h u) < mass h := by
  have hlt : SymmetricSpider.mass (shift h u u.1).val < SymmetricSpider.mass (h u.1).val := by
    rw [shift, Function.update_self]
    exact mass_move_lt u.2.property.1 u.2.property.2
  refine sum_lt_sum (fun q _ => ?_) ⟨u.1, mem_univ _, hlt⟩
  by_cases hq : q = u.1
  · subst q; exact hlt.le
  · rw [shift, Function.update_of_ne hq]

/-- Bellman recurrence on the product of histograms, with per-type interval tables. -/
def H (w : Spider k ℓ) (h : Histograms k ℓ) : Rat :=
  best (centerCharge w h) fun u : Cut h =>
    H w (shift h u) + I (w.weights u.1) u.2.val.1 u.2.val.2
termination_by mass h
decreasing_by exact mass_shift_lt h u

private theorem best_eq {α : Type} [Fintype α] (z : Rat) (f : α → Rat) (a : α) :
    ∃ b, best z f = z + f b := by
  have hn : (univ.image f).Nonempty := ⟨_, mem_image_of_mem f (mem_univ a)⟩
  obtain ⟨b, _, hb⟩ := mem_image.mp (min'_mem _ hn)
  exact ⟨b, by rw [best, dite_eq_left hn, hb]⟩

theorem H_le (w : Spider k ℓ) (h : Histograms k ℓ) (u : Cut h) :
    H w h ≤ centerCharge w h + (H w (shift h u) + I (w.weights u.1) u.2.val.1 u.2.val.2) := by
  let f (v : Cut h) := H w (shift h v) + I (w.weights v.1) v.2.val.1 v.2.val.2
  have hu := mem_image_of_mem f (mem_univ u)
  rw [H, best, dite_eq_left ⟨_, hu⟩]
  exact add_le_add_right (min'_le _ _ hu) _

theorem H_singleton (w : Spider k ℓ) : H w (histogram fun _ _ => 0) = 0 := by
  rw [H, best, dite_eq_right]
  rintro ⟨x, hx⟩
  obtain ⟨⟨q, ⟨j, t⟩, hj, ht⟩, _, _⟩ := mem_image.mp hx
  obtain ⟨_, rfl⟩ := histogram_pos.mp ht
  exact (not_lt_of_ge (Fin.zero_le j)) hj

def setLength (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q)) (j : Boundary (ℓ q)) : Lengths k ℓ :=
  Function.update f q (Function.update (f q) i j)

@[simp] theorem setLength_self (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q)) (j : Boundary (ℓ q)) :
    setLength f q i j q i = j := by simp [setLength]

private theorem setLength_restore (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q))
    (j : Boundary (ℓ q)) : setLength (setLength f q i j) q i (f q i) = f := by
  simp only [setLength, Function.update_self, Function.update_idem, Function.update_eq_self]

private theorem histogram_setLength (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q))
    {j t : Boundary (ℓ q)} (hi : f q i = t) (hj : j < t) (ht : 0 < (histogram f q).val t) :
    histogram (setLength f q i j) = shift (histogram f) ⟨q, (j, t), hj, ht⟩ := by
  funext p
  apply Subtype.ext
  by_cases hp : p = q
  · subst p
    simp only [histogram, setLength, shift, Function.update_self, histogram_update, hi]
  · simp only [histogram, setLength, shift, Function.update_of_ne hp]

private theorem H_extend (w : Spider k ℓ) (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q))
    {t : Boundary (ℓ q)} (hj : f q i < t) :
    H w (histogram (setLength f q i t)) ≤ centerCharge w (histogram (setLength f q i t)) +
      (H w (histogram f) + I (w.weights q) (f q i) t) := by
  have ht : 0 < (histogram (setLength f q i t) q).val t :=
    histogram_pos.mpr ⟨i, setLength_self ..⟩
  have hle := H_le w (histogram (setLength f q i t)) ⟨q, (f q i, t), hj, ht⟩
  rw [← histogram_setLength _ q i (setLength_self ..) hj ht, setLength_restore] at hle
  exact hle

/-! ### Labeled supports and legal cuts -/

/-- Representatives remember leg labels only for projection and reconstruction. -/
inductive Shape (k ℓ : Fin c → ℕ) where
  | center (f : Lengths k ℓ)
  | leg (q : Fin c) (i : Fin (k q)) (a b : Boundary (ℓ q)) (hab : a < b)

def Shape.support : Shape k ℓ → Finset (Vertex k ℓ)
  | .center f => central f
  | .leg q i a b _ => segment q i a b

def Shape.value (w : Spider k ℓ) : Shape k ℓ → Rat
  | .center f => H w (histogram f)
  | .leg q _ a b _ => I (w.weights q) a b

theorem central_zero (k ℓ : Fin c → ℕ) : central (fun _ _ => 0 : Lengths k ℓ) = {none} := by
  ext (_ | ⟨q, i, d⟩) <;> simp [central]

theorem central_full (k ℓ : Fin c → ℕ) :
    central (fun q _ => Fin.last (ℓ q) : Lengths k ℓ) = univ := by
  ext (_ | ⟨q, i, d⟩) <;> simp [central]

theorem segment_singleton (q : Fin c) (i : Fin (k q)) (d : Fin (ℓ q)) :
    segment q i d.castSucc d.succ = {point q i d} := by
  have h : (univ.filter fun e : Fin (ℓ q) =>
      d.castSucc.val ≤ e.val ∧ e.val < d.succ.val) = {d} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [segment, h, image_singleton]

private theorem central_subset {f g : Lengths k ℓ} (h : central f ⊆ central g) : f ≤ g := by
  intro q i
  change (f q i).val ≤ (g q i).val
  by_contra! hlt
  let d : Fin (ℓ q) := ⟨(g q i).val, by omega⟩
  have hm := mem_central.mp (h (mem_central.mpr (show d.val < (f q i).val from hlt)))
  exact lt_irrefl _ hm

private theorem segment_subset {q : Fin c} {i r : Fin (k q)} {a b s t : Boundary (ℓ q)}
    (hab : a < b) (h : segment q i a b ⊆ segment q r s t) : i = r ∧ s ≤ a ∧ b ≤ t := by
  change a.val < b.val at hab
  let x : Fin (ℓ q) := ⟨a.val, by omega⟩
  let y : Fin (ℓ q) := ⟨b.val - 1, by omega⟩
  have hx : point q i x ∈ segment q i a b := mem_segment.mpr ⟨rfl, le_rfl, hab⟩
  have hy : point q i y ∈ segment q i a b :=
    mem_segment.mpr ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩
  obtain ⟨hir, hs, _⟩ := mem_segment.mp (h hx)
  have ht : b.val - 1 < t.val := (mem_segment.mp (h hy)).2.2
  exact ⟨hir, hs, show b.val ≤ t.val by omega⟩

theorem Shape.support_injective : Function.Injective (Shape.support (k := k) (ℓ := ℓ)) := by
  rintro (f | ⟨q, i, a, b, hab⟩) (g | ⟨p, r, s, t, hst⟩) h
  · exact congrArg Shape.center (le_antisymm (central_subset h.le) (central_subset h.ge))
  · exact (center_notMem_segment p r s t (h.le (center_mem_central f))).elim
  · exact (center_notMem_segment q i a b (h.ge (center_mem_central g))).elim
  · let d : Fin (ℓ q) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    have hx : point q i d ∈ segment q i a b :=
      mem_segment.mpr ⟨rfl, le_rfl, hab⟩
    obtain rfl := type_of_mem_segment (h.le hx)
    obtain ⟨rfl, hs, ht⟩ := segment_subset hab h.le
    obtain ⟨_, ha, hb⟩ := segment_subset hst h.ge
    cases le_antisymm ha hs
    cases le_antisymm ht hb
    rfl

private def Split (w : Spider k ℓ) (S L R : Finset (Vertex k ℓ)) : Prop :=
  L ∪ R = S ∧ Disjoint L R ∧ HasCrossingEdge (spiderProblem w) L R

private theorem split_segment (w : Spider k ℓ) (q : Fin c) (i : Fin (k q))
    {a j b : Boundary (ℓ q)} (ha : a < j) (hb : j < b) :
    Split w (segment q i a b) (segment q i a j) (segment q i j b) := by
  change a.val < j.val at ha
  change j.val < b.val at hb
  refine ⟨?_, disjoint_left.mpr ?_, ?_⟩
  · unfold segment
    rw [← image_union]
    apply congrArg (image (point q i))
    ext e
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · intro x hx hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (not_lt_of_ge (mem_segment.mp hy).2.1) (mem_filter.mp he).2.2
  · let d : Fin (ℓ q) := ⟨j.val, by omega⟩
    exact ⟨parent q i d, parent_mem_segment.mpr ⟨rfl, ha, le_rfl⟩, point q i d,
      mem_segment.mpr ⟨rfl, le_rfl, hb⟩, Or.inl ⟨q, i, d, rfl, rfl⟩⟩

private theorem split_central (w : Spider k ℓ) (f : Lengths k ℓ) (q : Fin c) (i : Fin (k q))
    {t : Boundary (ℓ q)} (hj : f q i < t) :
    Split w (central (setLength f q i t)) (central f) (segment q i (f q i) t) := by
  change (f q i).val < t.val at hj
  refine ⟨?_, disjoint_left.mpr ?_, ?_⟩
  · ext (_ | ⟨p, r, d⟩)
    · simp
    · change point p r d ∈ _ ↔ point p r d ∈ _
      by_cases hp : p = q
      · subst p
        by_cases hr : r = i <;> simp [hr, setLength, Function.update_of_ne]; omega
      · have hn : point p r d ∉ segment q i (f q i) t := fun h => hp (type_of_mem_segment h)
        simp [hn, setLength, Function.update_of_ne hp]
  · intro x hx hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact (not_lt_of_ge (mem_filter.mp he).2.1) (mem_central.mp hx)
  · let d : Fin (ℓ q) := ⟨(f q i).val, by omega⟩
    exact ⟨parent q i d, parent_mem_central.mpr le_rfl, point q i d,
      mem_segment.mpr ⟨rfl, le_rfl, hj⟩, Or.inl ⟨q, i, d, rfl, rfl⟩⟩

/-! ### Projection of valid plans -/

/-- Orient a crossing edge away from the center. Its child starts an interval of
the same type and leg as the prefix or interval ending at the cut. -/
private theorem directed_merge (w : Spider k ℓ) (x y : Shape k ℓ)
    (hd : Disjoint x.support y.support) (q : Fin c) (i : Fin (k q)) (d : Fin (ℓ q))
    (hx : parent q i d ∈ x.support) (hy : point q i d ∈ y.support) :
    ∃ z : Shape k ℓ, z.support = x.support ∪ y.support ∧
      z.value w ≤ (spiderProblem w).card (x.support ∪ y.support) + (x.value w + y.value w) := by
  have hn := disjoint_left.mp hd hx
  have hm := disjoint_right.mp hd hy
  cases y with
  | center f =>
    exact False.elim (hn (parent_mem_central.mpr (mem_central.mp hy).le))
  | leg p r j t hj =>
    have hp := type_of_mem_segment hy
    subst p
    obtain ⟨rfl, hjd, hdt⟩ := mem_segment.mp hy
    have hpos : j.val = d.val := le_antisymm hjd (le_of_not_gt fun h =>
      hn (parent_mem_segment.mpr ⟨rfl, h, hdt.le⟩))
    cases x with
    | center f =>
      have hfi := parent_mem_central.mp hx
      have hif : ¬d.val < (f q i).val := fun h => hm (mem_central.mpr h)
      have he : f q i = j := Fin.ext (by omega)
      subst j
      have hu := (split_central w f q i hj).1
      refine ⟨.center (setLength f q i t), hu.symm, ?_⟩
      simpa only [Shape.support, Shape.value, hu, card_central] using H_extend w f q i hj
    | leg p r a b ha =>
      have hp := type_of_parent_mem hx
      subst p
      obtain ⟨rfl, _, hdb⟩ := parent_mem_segment.mp hx
      have hbd : ¬d.val < b.val := fun h => hm (mem_segment.mpr ⟨rfl, by omega, h⟩)
      have he : b = j := Fin.ext (by omega)
      subst b
      have hu := (split_segment w q i ha hj).1
      refine ⟨.leg q i a t (ha.trans hj), hu.symm, ?_⟩
      simpa only [Shape.support, Shape.value, hu, card_segment] using I_le (w.weights q) ha hj

private theorem merge (w : Spider k ℓ) (x y : Shape k ℓ) (hd : Disjoint x.support y.support)
    (h : HasCrossingEdge (spiderProblem w) x.support y.support) :
    ∃ z : Shape k ℓ, z.support = x.support ∪ y.support ∧
      z.value w ≤ (spiderProblem w).card (x.support ∪ y.support) + (x.value w + y.value w) := by
  obtain ⟨u, hu, v, hv, huv | hvu⟩ := h
  · obtain ⟨q, i, d, rfl, rfl⟩ := huv
    exact directed_merge w x y hd q i d hu hv
  · obtain ⟨q, i, d, rfl, rfl⟩ := hvu
    rw [union_comm, add_comm (x.value w)]
    exact directed_merge w y x hd.symm q i d hv hu

/-- Every valid tree projects to an orbit derivation on its exact support. -/
theorem project {w : Spider k ℓ} {S : Finset (Vertex k ℓ)} {t : JoinTree (Vertex k ℓ)}
    (ht : On (spiderProblem w) S t) :
    ∃ x : Shape k ℓ, x.support = S ∧ x.value w ≤ COut (spiderProblem w) t := by
  induction t generalizing S with
  | leaf v =>
    rw [← ht.1, JoinTree.leafSet_leaf, COut_leaf]
    cases v with
    | none => exact ⟨.center fun _ _ => 0, central_zero k ℓ, (H_singleton w).le⟩
    | some p =>
      obtain ⟨q, i, d⟩ := p
      exact ⟨.leg q i d.castSucc d.succ Fin.castSucc_lt_succ, segment_singleton q i d,
        (I_singleton (w.weights q) rfl).le⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hsplit⟩ := joinChildren ht
    obtain ⟨x, hx, hxl⟩ := ihl hl
    obtain ⟨y, hy, hyr⟩ := ihr hr
    rw [← hx, ← hy] at hsplit
    obtain ⟨z, hz, hle⟩ := merge w x y hsplit.2.1 hsplit.2.2.1
    refine ⟨z, hz.trans hsplit.1, ?_⟩
    rw [COut_join, ← hx, ← hy, add_assoc]
    exact hle.trans (add_le_add_right (add_le_add hxl hyr) _)

theorem lower (w : Spider k ℓ) (x : Shape k ℓ) : Lower (spiderProblem w) x.support (x.value w) := by
  intro t ht
  obtain ⟨y, hy, hle⟩ := project ht
  exact Shape.support_injective hy ▸ hle

/-! ### Realizing minimum-cost cuts -/

private def Witness (w : Spider k ℓ) (S : Finset (Vertex k ℓ)) (z : Rat) : Prop :=
  ∃ t, On (spiderProblem w) S t ∧ COut (spiderProblem w) t = z

private theorem witness_leaf (w : Spider k ℓ) (v : Vertex k ℓ) : Witness w {v} 0 :=
  ⟨.leaf v, ⟨JoinTree.leafSet_leaf v, by simp, trivial⟩, rfl⟩

private theorem witness_join {w : Spider k ℓ} {S L R : Finset (Vertex k ℓ)} {z x y : Rat}
    (hs : Split w S L R) (hl : Witness w L x) (hr : Witness w R y)
    (hz : z = (spiderProblem w).card S + (x + y)) : Witness w S z := by
  obtain ⟨l, hL, hx⟩ := hl
  obtain ⟨r, hR, hy⟩ := hr
  obtain ⟨hu, hd, hc⟩ := hs
  refine ⟨.join l r, ⟨by rw [JoinTree.leafSet_join, hL.1, hR.1, hu], ?_, ?_⟩, ?_⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    refine ⟨hL.2.1, hR.2.1, fun u hu v hv he => ?_⟩
    subst v
    rw [← hL.1, ← hR.1] at hd
    exact disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  · exact ⟨by rw [hL.1, hR.1]; exact hc, hL.2.2, hR.2.2⟩
  · rw [COut_join, hL.1, hR.1, hu, hx, hy, add_assoc, hz]

private theorem realize_segment (w : Spider k ℓ) (q : Fin c) (i : Fin (k q))
    (a b : Boundary (ℓ q)) (hab : a < b) :
    Witness w (segment q i a b) (I (w.weights q) a b) := by
  have hlt : a.val < b.val := hab
  by_cases hone : b.val = a.val + 1
  · let d : Fin (ℓ q) := ⟨a.val, by omega⟩
    have he : b = d.succ := Fin.ext hone
    rw [I_singleton _ hone, he, show a = d.castSucc from rfl, segment_singleton]
    exact witness_leaf w _
  · let j : Boundary (ℓ q) := ⟨a.val + 1, by omega⟩
    have hj : IntervalCut a b := ⟨j, Nat.lt_succ_self _, show a.val + 1 < b.val by omega⟩
    have hmin : ∃ m : IntervalCut a b, I (w.weights q) a b = intervalCharge (w.weights q) a b +
        (I (w.weights q) a m.val + I (w.weights q) m.val b) := by
      rw [I]
      exact best_eq _ _ hj
    obtain ⟨⟨m, ha, hb⟩, hm⟩ := hmin
    exact witness_join (split_segment w q i ha hb) (realize_segment w q i a m ha)
      (realize_segment w q i m b hb) (by rw [card_segment]; exact hm)
termination_by b.val - a.val
decreasing_by
  all_goals
    have h₁ : a.val < m.val := ha
    have h₂ : m.val < b.val := hb
    omega

private theorem realize_central (w : Spider k ℓ) (f : Lengths k ℓ) :
    Witness w (central f) (H w (histogram f)) := by
  by_cases hz : f = fun _ _ => 0
  · rw [hz, central_zero, H_singleton]
    exact witness_leaf w _
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hz
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hp
    have hpos : 0 < (histogram f p).val (f p r) := histogram_pos.mpr ⟨r, rfl⟩
    have hc : Cut (histogram f) := ⟨p, (0, f p r), Fin.pos_iff_ne_zero.mpr hr, hpos⟩
    have hmin : ∃ u : Cut (histogram f), H w (histogram f) = centerCharge w (histogram f) +
        (H w (shift (histogram f) u) + I (w.weights u.1) u.2.val.1 u.2.val.2) := by
      rw [H]
      exact best_eq _ _ hc
    obtain ⟨⟨q, ⟨j, t⟩, hj, ht⟩, he⟩ := hmin
    obtain ⟨i, hi⟩ := histogram_pos.mp ht
    change f q i = t at hi
    have hs := split_central w (setLength f q i j) q i (t := t) (by rw [setLength_self]; exact hj)
    rw [setLength_self, ← hi, setLength_restore, hi] at hs
    refine witness_join hs (realize_central w (setLength f q i j)) (realize_segment w q i j t hj) ?_
    rw [card_central, histogram_setLength f q i hi hj ht]
    exact he
termination_by mass (histogram f)
decreasing_by
  rw [histogram_setLength f q i hi hj ht]
  exact mass_shift_lt _ _

/-- Optimality holds on every labeled representative of each orbit. -/
theorem attained (w : Spider k ℓ) (x : Shape k ℓ) :
    Attained (spiderProblem w) x.support (x.value w) := by
  refine ⟨?_, lower w x⟩
  cases x with
  | center f => exact realize_central w f
  | leg q i a b hab => exact realize_segment w q i a b hab

def fullHist (k ℓ : Fin c → ℕ) : Histograms k ℓ := fun q =>
  ⟨SymmetricSpider.fullHist (k q) (ℓ q), by rw [← SymmetricSpider.histogram_full, sum_histogram]⟩

theorem histogram_full (k ℓ : Fin c → ℕ) :
    histogram (fun q _ => Fin.last (ℓ q) : Lengths k ℓ) = fullHist k ℓ :=
  funext fun q => Subtype.ext (SymmetricSpider.histogram_full (k q) (ℓ q))

theorem exists_optimal_multi_type_spider (w : Spider k ℓ) :
    ∃ t : JoinTree (Vertex k ℓ), IsOptimalPlan (spiderProblem w) t ∧
      COut (spiderProblem w) t = H w (fullHist k ℓ) := by
  have h := attained w (.center fun q _ => Fin.last (ℓ q))
  simp only [Shape.support, Shape.value, central_full, histogram_full] at h
  obtain ⟨⟨t, ht, he⟩, hlo⟩ := h
  refine ⟨t, ⟨on_univ_iff_valid.mp ht, fun u hu => ?_⟩, he⟩
  rw [he]
  exact hlo u (on_univ_iff_valid.mpr hu)

end MultiTypeSpider

/-! ## Exact state and transition counts -/

namespace MultiTypeSpider.Counts

open SymmetricSpider

variable {c : ℕ} (k ℓ : Fin c → ℕ)

abbrev CenterState := (q : Fin c) → CenterHist (k q) (ℓ q)

/-- Type-tagged interval entries, before any sharing between distinct leg types. -/
abbrev IntervalState := Σ q : Fin c, Interval (ℓ q)

abbrev State := CenterState k ℓ ⊕ IntervalState ℓ

/-- Only the cut type requires an occupied prefix. Every other histogram is free. -/
abbrev CenterTransition :=
  Σ q : Fin c, CenterCutTransition (k q) (ℓ q) ×
    ((r : {r : Fin c // r ≠ q}) → CenterHist (k r) (ℓ r))

abbrev IntervalTransition := Σ q : Fin c, IntervalSplitTransition (ℓ q)

abbrev Transition := CenterTransition k ℓ ⊕ IntervalTransition ℓ

theorem card_center_states :
    Fintype.card (CenterState k ℓ) = ∏ q, (k q + ℓ q).choose (ℓ q) := by
  simp only [CenterState, Fintype.card_pi, card_center_histograms]

theorem card_interval_states :
    Fintype.card (IntervalState ℓ) = ∑ q, (ℓ q + 1).choose 2 := by
  simp only [IntervalState, Fintype.card_sigma, card_leg_intervals]

theorem card_states :
    Fintype.card (State k ℓ) = (∏ q, (k q + ℓ q).choose (ℓ q)) + ∑ q, (ℓ q + 1).choose 2 := by
  rw [Fintype.card_sum, card_center_states, card_interval_states]

theorem card_center_transitions (hk : ∀ q, 1 ≤ k q) :
    Fintype.card (CenterTransition k ℓ) =
      ∑ q, (ℓ q + 1).choose 2 * (k q + ℓ q - 1).choose (ℓ q) *
        ∏ r ∈ univ.erase q, (k r + ℓ r).choose (ℓ r) := by
  unfold CenterTransition
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.card_prod, card_center_cuts _ _ (hk q), Fintype.card_pi]
  simp_rw [card_center_histograms]
  rw [prod_subtype (univ.erase q) (p := fun r => r ≠ q) (by simp)]

theorem card_interval_transitions :
    Fintype.card (IntervalTransition ℓ) = ∑ q, (ℓ q + 1).choose 3 := by
  simp only [IntervalTransition, Fintype.card_sigma, card_interval_splits]

theorem card_transitions (hk : ∀ q, 1 ≤ k q) :
    Fintype.card (Transition k ℓ) =
      (∑ q, (ℓ q + 1).choose 2 * (k q + ℓ q - 1).choose (ℓ q) *
        ∏ r ∈ univ.erase q, (k r + ℓ r).choose (ℓ r)) + ∑ q, (ℓ q + 1).choose 3 := by
  rw [Fintype.card_sum, card_center_transitions k ℓ hk, card_interval_transitions]

/-- For each center state, possible cuts inject into typed intervals. -/
theorem card_center_transitions_le (hk : ∀ q, 1 ≤ k q) :
    Fintype.card (CenterTransition k ℓ) ≤
      Fintype.card (IntervalState ℓ) * Fintype.card (CenterState k ℓ) := by
  rw [card_center_transitions k ℓ hk, card_interval_states, card_center_states, sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right _ (Nat.choose_le_choose (ℓ q) (Nat.sub_le _ 1))).trans_eq
    (mul_prod_erase univ (fun r => (k r + ℓ r).choose (ℓ r)) (mem_univ q))

variable {K L : ℕ}

theorem card_center_states_le (hK : 1 ≤ K) (hk : ∀ q, k q ≤ K) (hℓ : ∀ q, ℓ q ≤ L) :
    Fintype.card (CenterState k ℓ) ≤ (L + 1) ^ (c * L) * K ^ (c * L) := by
  rw [card_center_states]
  calc
    _ ≤ ∏ _q : Fin c, ((L + 1) * K) ^ L := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun q _ => ?_
      have h : k q + ℓ q ≤ (L + 1) * K := by
        rw [Nat.succ_mul]
        exact (Nat.add_comm _ _).le.trans
          (Nat.add_le_add ((hℓ q).trans (Nat.le_mul_of_pos_right L hK)) (hk q))
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans ((Nat.descFactorial_le_pow _ _).trans
        ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by positivity) (hℓ q))))
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm L c, Nat.mul_pow]

private theorem sum_choose_le (hℓ : ∀ q, ℓ q ≤ L) (i : ℕ) :
    (∑ q, (ℓ q + 1).choose i) ≤ c * (L + 1).choose i := by
  calc
    _ ≤ ∑ _q : Fin c, (L + 1).choose i :=
      sum_le_sum fun q _ => Nat.choose_le_choose i (Nat.succ_le_succ (hℓ q))
    _ = _ := by simp

/-- For a nonempty family of types, the total leg count is an admissible bound `K`. -/
theorem polynomial_bounds (hK : 1 ≤ K) (hk : ∀ q, 1 ≤ k q) (hkK : ∀ q, k q ≤ K)
    (hℓ : ∀ q, ℓ q ≤ L) :
    Fintype.card (State k ℓ) ≤
      ((L + 1) ^ (c * L) + c * (L + 1).choose 2) * K ^ (c * L) ∧
    Fintype.card (Transition k ℓ) ≤
      (c * (L + 1).choose 2 * (L + 1) ^ (c * L) + c * (L + 1).choose 3) * K ^ (c * L) := by
  have hC := card_center_states_le k ℓ hK hkK hℓ
  have hI : Fintype.card (IntervalState ℓ) ≤ c * (L + 1).choose 2 := by
    rw [card_interval_states]
    exact sum_choose_le ℓ hℓ 2
  have hp := Nat.one_le_pow (c * L) K hK
  constructor
  · rw [Fintype.card_sum, Nat.add_mul]
    exact Nat.add_le_add hC (hI.trans (Nat.le_mul_of_pos_right _ hp))
  · rw [Fintype.card_sum, card_interval_transitions, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add ((card_center_transitions_le k ℓ hk).trans (Nat.mul_le_mul hI hC))
      ((sum_choose_le ℓ hℓ 3).trans (Nat.le_mul_of_pos_right _ hp))

theorem length_two_bounds (hK : 1 ≤ K) (hk : ∀ q, 1 ≤ k q) (hkK : ∀ q, k q ≤ K) :
    Fintype.card (State k (fun _ => 2)) ≤ (3 ^ (2 * c) + c * 3) * K ^ (2 * c) ∧
    Fintype.card (Transition k (fun _ => 2)) ≤ (c * 3 * 3 ^ (2 * c) + c) * K ^ (2 * c) := by
  simpa only [Nat.mul_comm c 2, show (2 + 1).choose 2 = 3 by decide,
    show (2 + 1).choose 3 = 1 by decide, Nat.mul_one] using
    polynomial_bounds k (fun _ => 2) hK hk hkK (L := 2) (fun _ => le_rfl)

/-- Count the actual recursive calls in `H`: move the selected leg type outside
the sum, then split off its histogram from the product. -/
theorem card_recurrence_cuts :
    Fintype.card (Σ h : Histograms k ℓ, Cut h) = Fintype.card (CenterTransition k ℓ) := by
  unfold Cut CenterTransition
  simp only [Fintype.card_sigma, Fintype.card_prod]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  let e := Equiv.piSplitAt q (fun i => CenterHist (k i) (ℓ i))
  let f : (Σ h : CenterHist (k q) (ℓ q), PrefixCut h.val) ≃ CenterCutTransition (k q) (ℓ q) :=
    { toFun := fun ⟨h, p, ht, hu⟩ => ⟨⟨p, ht⟩, h, hu⟩
      invFun := fun ⟨⟨p, ht⟩, h, hu⟩ => ⟨h, p, ht, hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf := Fintype.card_congr f
  simp only [Fintype.card_sigma] at hf
  rw [← hf, sum_mul]
  refine (Fintype.sum_equiv e _ (fun z => Fintype.card (PrefixCut z.1.val))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  exact (show (∑ _y : ((r : {r : Fin c // r ≠ q}) → CenterHist (k r) (ℓ r)),
    Fintype.card (PrefixCut x.val)) = _ by rw [sum_const, card_univ, smul_eq_mul, mul_comm])

/-- The non-center table uses `I` on half-open intervals `[a,b)`. -/
abbrev IntervalCalls := Σ q, Σ ab : BoundaryPair (ℓ q + 1), IntervalCut ab.val.1 ab.val.2

def intervalCallsEquiv : IntervalCalls ℓ ≃ IntervalTransition ℓ :=
  Equiv.sigmaCongrRight fun _ =>
    { toFun := fun ⟨⟨(a,b), _⟩, j, h, g⟩ => ⟨(a,j,b), h, g⟩
      invFun := fun ⟨(a,j,b), h,g⟩ => ⟨⟨(a,b), h.trans g⟩, j, h, g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_recurrence (hk : ∀ q, 1 ≤ k q) :
    Fintype.card ((Σ h : Histograms k ℓ, Cut h) ⊕ IntervalCalls ℓ) =
      (∑ q, (ℓ q + 1).choose 2 * (k q + ℓ q - 1).choose (ℓ q) *
        ∏ r ∈ univ.erase q, (k r + ℓ r).choose (ℓ r)) + ∑ q, (ℓ q + 1).choose 3 := by
  rw [Fintype.card_sum, card_recurrence_cuts, Fintype.card_congr (intervalCallsEquiv ℓ),
    ← Fintype.card_sum]
  exact card_transitions k ℓ hk

end MultiTypeSpider.Counts

/-- A quotient state is presented by any one of its physical representatives. At a
join the children are realized across an actual edge. The price and the output
representative may be chosen independently in the parent orbit. Minimizing over
these derivations thus minimizes the charge separately at every internal node. -/
inductive PoolDerives {n : ℕ} (p : Problem (Fin n))
    (reps : Finset (Fin n) → List (Finset (Fin n)))
    (ok : Finset (Fin n) → Finset (Fin n) → Prop) : Finset (Fin n) → Rat → Prop where
  | leaf (v : Fin n) : PoolDerives p reps ok {v} 0
  | join {L R U S : Finset (Fin n)} {x y : Rat} :
      PoolDerives p reps ok L x → PoolDerives p reps ok R y →
      Disjoint L R → HasCrossingEdge p L R → ok L R →
      U ∈ reps (L ∪ R) → S ∈ reps (L ∪ R) →
      PoolDerives p reps ok S (p.card U + x + y)

/-! ## Pooling pendants on a path -/

namespace PathPooling

/-- `0, 1, 2, 3` are `A, b, m, B`. Only `m` has non-unit base, and the
two non-unit edge factors occur precisely when their endpoints are present. -/
def problem (s : Rat) : Problem (Fin 4) where
  Adj i j := i.val + 1 = j.val
  card S := max 0 (if 2 ∈ S then
    s ^ 2 * (if 1 ∈ S then 1 / s else 1) * (if 3 ∈ S then 1 / s else 1)
    else 1)

variable {s : Rat}

private theorem charges (hs : 2 ≤ s) (S : Finset (Fin 4)) :
    (problem s).card S = if 2 ∈ S then
      (if 1 ∈ S ∧ 3 ∈ S then 1 else if 1 ∈ S ∨ 3 ∈ S then s else s ^ 2)
      else 1 := by
  have h : 0 < s := by linarith
  have a : s ^ 2 * s⁻¹ = s := by rw [sq, mul_assoc, mul_inv_cancel₀ h.ne', mul_one]
  have b : s * s⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  by_cases hm : 2 ∈ S
  · by_cases hb : 1 ∈ S <;> by_cases hB : 3 ∈ S <;>
      simp [problem, hm, hb, hB, a, b, max_eq_right h.le, max_eq_right (sq_nonneg s)]
  · simp [problem, hm]

private theorem unit_le (hs : 2 ≤ s) (S : Finset (Fin 4)) : 1 ≤ (problem s).card S := by
  rw [charges hs]
  split_ifs <;> nlinarith

/-- A subtree containing the right pendant without its anchor must be a singleton. -/
private theorem isolated {t : JoinTree (Fin 4)} (ht : NoCrossProducts (problem s) t)
    (hB : 3 ∈ t.leafSet) (hm : 2 ∉ t.leafSet) : t.leafSet = {3} := by
  induction t with
  | leaf v =>
    simp only [JoinTree.leafSet_leaf, mem_singleton] at hB
    rw [JoinTree.leafSet_leaf, hB]
  | join l r ihl ihr =>
    rcases ht with ⟨⟨x, hx, y, hy, he⟩, hl, hr⟩
    simp only [JoinTree.leafSet_join, mem_union, not_or] at hB hm
    change x.val + 1 = y.val ∨ y.val + 1 = x.val at he
    rcases hB with h | h
    · rw [ihl hl h hm.1, mem_singleton] at hx
      have : y = 2 := by omega
      exact (hm.2 (this ▸ hy)).elim
    · rw [ihr hr h hm.2, mem_singleton] at hy
      have : x = 2 := by omega
      exact (hm.1 (this ▸ hx)).elim

private theorem middle {t : JoinTree (Fin 4)} (ht : NoCrossProducts (problem s) t)
    (hb : 1 ∈ t.leafSet) (hB : 3 ∈ t.leafSet) : 2 ∈ t.leafSet := by
  by_contra hm
  rw [isolated ht hB hm] at hb
  exact (by decide : (1 : Fin 4) ∉ ({3} : Finset _)) hb

/-- Every join costs at least one. Once `m` meets a neighbor the physical
subtree has paid at least one surcharge `s - 1`: if both neighbors are present,
one child has already paid it, since `b, B` cannot meet without `m`. -/
private theorem physical_bound (hs : 2 ≤ s) (t : JoinTree (Fin 4))
    (hn : t.leaves.Nodup) (ht : NoCrossProducts (problem s) t) :
    (t.leafSet.card : Rat) ≤ COut (problem s) t + 1 ∧
    (2 ∈ t.leafSet → 1 ∈ t.leafSet ∨ 3 ∈ t.leafSet →
      (t.leafSet.card : Rat) + s ≤ COut (problem s) t + 2) := by
  induction t with
  | leaf v =>
    simp only [JoinTree.leafSet_leaf, mem_singleton, COut_leaf, card_singleton, Nat.cast_one]
    constructor
    · exact le_of_eq (zero_add _).symm
    · intro hm h; omega
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hl, hr, _⟩ := List.nodup_append.mp hn
    obtain ⟨al, bl⟩ := ihl hl ht.2.1
    obtain ⟨ar, br⟩ := ihr hr ht.2.2
    rw [JoinTree.leafSet_join, card_union_of_disjoint hd, Nat.cast_add, COut_join]
    have hu := unit_le hs (l.leafSet ∪ r.leafSet)
    refine ⟨by linarith, ?_⟩
    intro hm hnbr
    by_cases h : 1 ∈ l.leafSet ∪ r.leafSet ∧ 3 ∈ l.leafSet ∪ r.leafSet
    · have hpaid : (2 ∈ l.leafSet ∧ (1 ∈ l.leafSet ∨ 3 ∈ l.leafSet)) ∨
          (2 ∈ r.leafSet ∧ (1 ∈ r.leafSet ∨ 3 ∈ r.leafSet)) := by
        have ml := middle ht.2.1
        have mr := middle ht.2.2
        simp only [mem_union] at h hm
        grind only
      rcases hpaid with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · linarith [bl hm hn]
      · linarith [br hm hn]
    · rw [charges hs, ite_eq_left hm, ite_eq_right h, ite_eq_left hnbr]
      linarith

theorem physical_lower (hs : 2 ≤ s) (t : JoinTree (Fin 4)) (ht : IsValidPlan (problem s) t) :
    s + 2 ≤ COut (problem s) t := by
  have h := (physical_bound hs t ht.1.1 ht.2).2
  rw [ht.1.2] at h
  specialize h (mem_univ _) (Or.inl (mem_univ _))
  norm_num at h
  linarith

theorem physical_optimum (hs : 2 ≤ s) :
    ∃ t, IsOptimalPlan (problem s) t ∧ COut (problem s) t = s + 2 := by
  let t : JoinTree (Fin 4) := .join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
  have ht : IsValidPlan (problem s) t := by
    refine ⟨⟨by decide, by decide⟩, ⟨2, by decide, 3, by decide, .inl rfl⟩, ?_, trivial⟩
    exact ⟨⟨1, by decide, 2, by decide, .inl rfl⟩,
      ⟨⟨0, by decide, 1, by decide, .inl rfl⟩, trivial, trivial⟩, trivial⟩
  have cost : COut (problem s) t = s + 2 := by
    norm_num [t, charges hs]
    ring
  exact ⟨t, ⟨ht, fun u hu => cost.le.trans (physical_lower hs u hu)⟩, cost⟩

/-- Non-leaf representatives agree on the internal footprint `{b,m}` and the
number of pendants. Each present pendant must have its anchor in the footprint. -/
noncomputable def reps (S : Finset (Fin 4)) : List (Finset (Fin 4)) :=
  (univ.powerset.filter fun T =>
    T ∩ {1, 2} = S ∩ {1, 2} ∧ (T \ {1, 2}).card = (S \ {1, 2}).card ∧
    (0 ∈ T → 1 ∈ T) ∧ (3 ∈ T → 2 ∈ T)).toList

private theorem mem_reps {U S : Finset (Fin 4)} :
    U ∈ reps S ↔ U ∩ {1, 2} = S ∩ {1, 2} ∧ (U \ {1, 2}).card = (S \ {1, 2}).card ∧
      (0 ∈ U → 1 ∈ U) ∧ (3 ∈ U → 2 ∈ U) := by
  simp [reps]

private theorem rep_size {U S : Finset (Fin 4)} (h : U ∈ reps S) : U.card = S.card := by
  obtain ⟨hc, hn, _⟩ := mem_reps.mp h
  rw [← card_sdiff_add_card_inter U {1, 2}, hc, hn, card_sdiff_add_card_inter]

def Pooled (s : Rat) := PoolDerives (problem s) reps (fun _ _ => True)

theorem pooled_lower (hs : 2 ≤ s) {S : Finset (Fin 4)} {z : Rat} (h : Pooled s S z) :
    (S.card : Rat) ≤ z + 1 := by
  induction h with
  | leaf => simp
  | @join L R U S x y _ _ hd _ _ _ hS hl hr =>
    rw [rep_size hS, card_union_of_disjoint hd, Nat.cast_add]
    linarith [unit_le hs U]

/-- Build `((A,b),m),B`, pricing the intermediate `{A,b,m}` at `{b,m,B}`. -/
theorem pooled_optimum (hs : 2 ≤ s) : IsLeast {z | Pooled s univ z} 3 := by
  constructor
  · have ab : Pooled s {0, 1} ((problem s).card {0, 1} + 0 + 0) :=
      PoolDerives.join (.leaf 0) (.leaf 1) (by decide) ⟨0, by decide, 1, by decide, .inl rfl⟩
        trivial (mem_reps.mpr (by decide)) (mem_reps.mpr (by decide))
    norm_num [charges hs] at ab
    have abm : Pooled s {0, 1, 2} ((problem s).card {1, 2, 3} + 1 + 0) :=
      PoolDerives.join ab (.leaf 2) (by decide) ⟨1, by decide, 2, by decide, .inl rfl⟩
        trivial (mem_reps.mpr (by decide)) (mem_reps.mpr (by decide))
    norm_num [charges hs] at abm
    have full : Pooled s univ ((problem s).card univ + 2 + 0) :=
      PoolDerives.join abm (.leaf 3) (by decide) ⟨2, by decide, 3, by decide, .inl rfl⟩
        trivial (mem_reps.mpr (by decide)) (mem_reps.mpr (by decide))
    norm_num [charges hs] at full
    exact full
  · intro z hz
    have h := pooled_lower hs (S := univ) (z := z) hz
    norm_num at h
    linarith

theorem gap (hs : 2 ≤ s) :
    ∃ t, IsOptimalPlan (problem s) t ∧ COut (problem s) t = s + 2 ∧
      IsLeast {z | Pooled s univ z} 3 ∧ 3 < COut (problem s) t := by
  obtain ⟨t, ht, hc⟩ := physical_optimum hs
  exact ⟨t, ht, hc, pooled_optimum hs, by linarith⟩

theorem unbounded_ratio (K : Rat) :
    ∃ s : Rat, 2 ≤ s ∧ ∃ t, IsOptimalPlan (problem s) t ∧
      IsLeast {z | Pooled s univ z} 3 ∧ K < COut (problem s) t / 3 := by
  have hs : (2 : Rat) ≤ max 2 (3 * K) := le_max_left _ _
  obtain ⟨t, ht, hc, hq, _⟩ := gap hs
  refine ⟨_, hs, t, ht, hq, ?_⟩
  rw [hc, lt_div_iff₀ (by norm_num : (0 : Rat) < 3)]
  linarith [le_max_right (2 : Rat) (3 * K)]

end PathPooling

/-! ## Weighted-twin table size and potential shifts -/

section CountBox

variable {r : ℕ} (m : Fin r → ℕ)

abbrev CountBox := (i : Fin r) → Fin (m i + 1)

/-- The box includes zero. Filtering by connectivity can only reduce its size. -/
theorem state_count : Fintype.card (CountBox m) = ∏ i, (m i + 1) := by
  simp [CountBox, Fintype.card_pi]

/-- A raw ordered split is two vectors; their sum determines the parent. -/
abbrev BoxSplit := {ab : (Fin r → ℕ) × (Fin r → ℕ) // ∀ i, ab.1 i + ab.2 i ≤ m i}

/-- In coordinate i, encode (a,b) by the two boundaries a < a+b+1. -/
def splitEquiv : BoxSplit m ≃ ((i : Fin r) → SymmetricSpider.BoundaryPair (m i + 2)) where
  toFun := fun ⟨(a,b), h⟩ i =>
    have hi : a i + b i ≤ m i := h i
    ⟨(⟨a i, by omega⟩, ⟨a i + b i + 1, by omega⟩), by simp⟩
  invFun := fun f => ⟨(fun i => (f i).val.1.val,
    fun i => (f i).val.2.val - (f i).val.1.val - 1), by
      intro i
      have h := (f i).val.2.isLt
      have hlt : (f i).val.1.val < (f i).val.2.val := (f i).property
      dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨a,b⟩, h⟩
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp; omega
  right_inv := by
    intro f
    funext i
    apply Subtype.ext
    refine Prod.ext rfl (Fin.ext ?_)
    have hlt : (f i).val.1.val < (f i).val.2.val := (f i).property
    dsimp; omega

noncomputable instance : Fintype (BoxSplit m) := Fintype.ofEquiv _ (splitEquiv m).symm

theorem ordered_split_count :
    Fintype.card (BoxSplit m) = ∏ i, ((m i + 1) * (m i + 2) / 2) := by
  rw [Fintype.card_congr (splitEquiv m), Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [SymmetricSpider.card_boundary_pairs, Nat.choose_two_right, Nat.mul_comm]
  rfl

theorem transition_bound {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
    (d : WeightedTwin.Layout p r) :
    Nat.card {ab : BoxSplit m // WeightedTwin.Split d (ab.val.1 + ab.val.2) ab.val.1 ab.val.2} ≤
      ∏ i, ((m i + 1) * (m i + 2) / 2) := by
  classical
  rw [← ordered_split_count, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

end CountBox

section CountPotentials

variable {r : ℕ} (c ψ : (Fin r → ℕ) → Rat)

/-- Class leaves can repeat. The root vector is the multiset of leaf labels. -/
def vector : JoinTree (Fin r) → Fin r → ℕ
  | .leaf i => fun j => if j = i then 1 else 0
  | .join l t => vector l + vector t

def price (w : (Fin r → ℕ) → (Fin r → ℕ) → Rat) : JoinTree (Fin r) → Rat
  | .leaf _ => 0
  | .join l t => w (vector l) (vector t) + price w l + price w t

def delta (a b : Fin r → ℕ) : Rat := c (a + b) + ψ (a + b) - ψ a - ψ b

theorem count_telescoping (hψ : ∀ i, ψ (vector (.leaf i)) = 0) (t : JoinTree (Fin r)) :
    price (delta c ψ) t = price (fun a b => c (a + b)) t + ψ (vector t) := by
  induction t with
  | leaf i => rw [hψ]; simp [price]
  | join l t hl ht => rw [price, price, hl, ht, delta, vector]; ring

/-- `legal` may impose any class graph, crossing rule or additional restrictions. -/
theorem count_optimum_unchanged (hψ : ∀ i, ψ (vector (.leaf i)) = 0)
    (legal : JoinTree (Fin r) → Prop) (k : Fin r → ℕ) :
    {z : Rat | ∃ t, legal t ∧ vector t = k ∧ price (delta c ψ) t - ψ k = z} =
    {z : Rat | ∃ t, legal t ∧ vector t = k ∧ price (fun a b => c (a + b)) t = z} := by
  ext z
  simp only [Set.mem_ofPred_eq, count_telescoping c ψ hψ]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun he => by simp [he]

end CountPotentials

/-! ## Sparse lower-bound certificates for the finite obstructions -/


namespace Certificates

variable {n : ℕ} {p : Problem (Fin n)}
  {reps : Finset (Fin n) → List (Finset (Fin n))}
  {ok : Finset (Fin n) → Finset (Fin n) → Prop}

abbrev Row (n : ℕ) := Finset (Fin n) × Rat

/-- A sparse Bellman certificate needs rows only for states reachable below the
cutoff. States at or above the cutoff cannot participate in any cheaper plan. -/
def Covered (rows : List (Row n)) (cap : Rat) (S : Finset (Fin n)) (z : Rat) : Prop :=
  cap ≤ z ∨ ∃ e ∈ rows, e.1 = S ∧ e.2 ≤ z

def Closed (p : Problem (Fin n)) (reps : Finset (Fin n) → List (Finset (Fin n)))
    (ok : Finset (Fin n) → Finset (Fin n) → Prop) (rows : List (Row n)) (cap : Rat) : Prop :=
  (∀ v, Covered rows cap {v} 0) ∧
  (∀ l ∈ rows, ∀ r ∈ rows, Disjoint l.1 r.1 → HasCrossingEdge p l.1 r.1 → ok l.1 r.1 →
    ∀ U ∈ reps (l.1 ∪ r.1), ∀ S ∈ reps (l.1 ∪ r.1),
      Covered rows cap S (p.card U + l.2 + r.2)) ∧
  (∀ e ∈ rows, e.1 ≠ univ)

instance (rows : List (Row n)) (cap : Rat) (S : Finset (Fin n)) (z : Rat) :
    Decidable (Covered rows cap S z) := by unfold Covered; infer_instance

instance (p : Problem (Fin n)) [DecidableRel p.Adj] (L R : Finset (Fin n)) :
    Decidable (HasCrossingEdge p L R) := by unfold HasCrossingEdge CrossAdj; infer_instance

instance (p : Problem (Fin n)) [DecidableRel p.Adj]
    (reps : Finset (Fin n) → List (Finset (Fin n)))
    (ok : Finset (Fin n) → Finset (Fin n) → Prop) [DecidableRel ok]
    (rows : List (Row n)) (cap : Rat) : Decidable (Closed p reps ok rows cap) := by
  unfold Closed; infer_instance

theorem covered_mono {rows : List (Row n)} {cap x y : Rat} {S : Finset (Fin n)}
    (h : Covered rows cap S x) (hxy : x ≤ y) : Covered rows cap S y := by
  rcases h with h | ⟨e, he, hs, hz⟩
  · exact .inl (h.trans hxy)
  · exact .inr ⟨e, he, hs, hz.trans hxy⟩

theorem certify {rows : List (Row n)} {cap z : Rat}
    (hp : ∀ S, 0 ≤ p.card S) (hc : Closed p reps ok rows cap)
    (hd : PoolDerives p reps ok univ z) : cap ≤ z := by
  suffices ∀ S x, PoolDerives p reps ok S x → 0 ≤ x ∧ Covered rows cap S x by
    rcases (this _ _ hd).2 with h | ⟨e, he, eq, _⟩
    · exact h
    · exact False.elim (hc.2.2 _ he eq)
  intro S x h
  induction h with
  | leaf v => exact ⟨le_rfl, hc.1 v⟩
  | @join L R U S x y _ _ dis cross legal hu hs ihl ihr =>
    have hn := hp U
    refine ⟨by linarith [ihl.1, ihr.1], ?_⟩
    rcases ihl.2 with hl | ⟨l, hl, rfl, hxl⟩
    · exact .inl (by linarith [ihr.1])
    rcases ihr.2 with hr | ⟨r, hr, rfl, hyr⟩
    · exact .inl (by linarith [ihl.1])
    exact covered_mono (hc.2.1 l hl r hr dis cross legal U hu S hs) (by linarith)

def Allowed (ok : Finset (Fin n) → Finset (Fin n) → Prop) : JoinTree (Fin n) → Prop
  | .leaf _ => True
  | .join l r => ok l.leafSet r.leafSet ∧ Allowed ok l ∧ Allowed ok r

def physical (S : Finset (Fin n)) := [S]

theorem project {t : JoinTree (Fin n)} (h : IsValidPlan p t) (ha : Allowed ok t) :
    PoolDerives p physical ok univ (COut p t) := by
  rw [← h.1.2]
  obtain ⟨⟨hn, -⟩, hc⟩ := h
  induction t with
  | leaf v => exact .leaf v
  | join l r ihl ihr =>
    rw [COut_join, JoinTree.leafSet_join]
    have hnd := List.nodup_append.mp hn
    exact .join (ihl ha.2.1 hc.2.1 hnd.1) (ihr ha.2.2 hc.2.2 hnd.2.1)
      (children_leafSets_disjoint l r hn) hc.1 ha.1 (by simp [physical]) (by simp [physical])

abbrev free (_ _ : Finset (Fin n)) : Prop := True

theorem lower {rows : List (Row n)} {cap : Rat}
    (hp : ∀ S, 0 ≤ p.card S) (hc : Closed p physical free rows cap)
    {t : JoinTree (Fin n)} (h : IsValidPlan p t) : cap ≤ COut p t := by
  apply certify hp hc (project h _)
  clear h
  induction t <;> simp_all [Allowed, free]

theorem nonnegative (h : ∀ S ∈ (univ : Finset (Fin n)).powerset, 0 ≤ p.card S) :
    ∀ S, 0 ≤ p.card S := fun S => h S (mem_powerset.mpr (subset_univ _))

def Minimum (p : Problem (Fin n)) (z : Rat) : Prop :=
  (∃ t, IsValidPlan p t ∧ COut p t = z) ∧ ∀ t, IsValidPlan p t → z ≤ COut p t

def PoolMinimum (p : Problem (Fin n)) (reps : Finset (Fin n) → List (Finset (Fin n)))
    (z : Rat) : Prop :=
  PoolDerives p reps free univ z ∧ ∀ y, PoolDerives p reps free univ y → z ≤ y

theorem pooled_join {L R U S : Finset (Fin n)} {x y z : Rat}
    (hl : PoolDerives p reps free L x) (hr : PoolDerives p reps free R y)
    (hd : Disjoint L R) (he : HasCrossingEdge p L R)
    (hu : U ∈ reps (L ∪ R)) (hs : S ∈ reps (L ∪ R)) (hz : p.card U + x + y = z) :
    PoolDerives p reps free S z := by
  rw [← hz]
  exact .join hl hr hd he trivial hu hs

/-- Spine a,b,m,r,s has numbers 0,…,4. The pendant leaves A and B have numbers 5,6. -/
def release : Problem (Fin 7) where
  Adj x y := (x, y) ∈ ([(0,1), (1,2), (2,3), (3,4), (1,5), (2,6)] : List (Fin 7 × Fin 7))
  card S :=
    (if 1 ∈ S then (10000 : Rat) else 1) * (if 2 ∈ S then 10000 else 1) *
    (if 3 ∈ S then 10000 else 1) *
    (if 0 ∈ S ∧ 1 ∈ S then 1/10000 else 1) *
    (if 1 ∈ S ∧ 2 ∈ S then 1/100 else 1) *
    (if 2 ∈ S ∧ 3 ∈ S then 1/100 else 1) *
    (if 3 ∈ S ∧ 4 ∈ S then 1/10000 else 1) *
    (if 1 ∈ S ∧ 5 ∈ S then 1/2 else 1) *
    (if 2 ∈ S ∧ 6 ∈ S then 1/4 else 1)

instance : DecidableRel release.Adj := by unfold release; infer_instance

theorem release_nonneg : ∀ S, 0 ≤ release.card S := by
  apply nonnegative; decide +kernel

open JoinTree

def releasePlan : JoinTree (Fin 7) :=
  .join (.join (.join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 5)) (.leaf 2))
    (.join (.leaf 3) (.leaf 4))) (.leaf 6)

/-- Commuting children at any collection of internal nodes. -/
inductive UpToSwap : JoinTree (Fin n) → JoinTree (Fin n) → Prop where
  | leaf (v) : UpToSwap (.leaf v) (.leaf v)
  | straight {l r a b} : UpToSwap l a → UpToSwap r b → UpToSwap (.join l r) (.join a b)
  | flipped {l r a b} : UpToSwap l a → UpToSwap r b → UpToSwap (.join l r) (.join b a)

theorem UpToSwap.invariant (p : Problem (Fin n)) {t u : JoinTree (Fin n)} (h : UpToSwap t u) :
    t.leafSet = u.leafSet ∧ COut p t = COut p u := by
  induction h with
  | leaf => exact ⟨rfl, rfl⟩
  | straight _ _ hl hr => simp only [leafSet_join, COut_join, hl.1, hr.1, hl.2, hr.2, and_self]
  | flipped _ _ hl hr =>
    simp only [leafSet_join, COut_join, hl.1, hr.1, hl.2, hr.2]
    exact ⟨union_comm _ _, by rw [union_comm]; ring⟩

private def treeEq : (l r : JoinTree (Fin n)) → Decidable (l = r)
  | .leaf x, .leaf y => decidable_of_iff (x = y) (leaf.injEq ..).symm.to_iff
  | .join l r, .join a b =>
    let _ := treeEq l a
    let _ := treeEq r b
    decidable_of_iff (l = a ∧ r = b) (join.injEq ..).symm.to_iff
  | .leaf _, .join _ _ | .join _ _, .leaf _ => isFalse (by intro h; cases h)

local instance : DecidableEq (JoinTree (Fin n)) := treeEq

/-- Unlike cost-only certificates, this list retains the tree for each cheap
partial plan. Closure below 54 certifies uniqueness up to commuting children. -/
private def cheap : List (JoinTree (Fin 7)) :=
  let ab := join (leaf 0) (leaf 1)
  let rs := join (leaf 3) (leaf 4)
  let abA := join ab (leaf 5)
  let wing := join abA (leaf 2)
  [leaf 0, leaf 1, leaf 2, leaf 3, leaf 4, leaf 5, leaf 6, ab, rs, abA, wing, join wing rs,
    releasePlan]

private theorem cheap_closed : ∀ a ∈ cheap, ∀ b ∈ cheap, Disjoint a.leafSet b.leafSet →
    HasCrossingEdge release a.leafSet b.leafSet → COut release (.join a b) < 54 →
    join a b ∈ cheap ∨ join b a ∈ cheap := by decide +kernel

private theorem classify {t : JoinTree (Fin 7)} (hn : t.leaves.Nodup)
    (hv : NoCrossProducts release t) (hz : COut release t < 54) :
    ∃ u ∈ cheap, UpToSwap t u := by
  induction t with
  | leaf v =>
    have h : ∀ i : Fin 7, leaf i ∈ cheap := by decide +kernel
    exact ⟨_, h v, .leaf v⟩
  | join l r ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨nl, nr, -⟩ := List.nodup_append.mp hn
    obtain ⟨he, vl, vr⟩ := hv
    rw [COut_join] at hz
    have h := release_nonneg (l.leafSet ∪ r.leafSet)
    obtain ⟨a, ha, hl⟩ := ihl nl vl (by linarith [costNonneg release release_nonneg r])
    obtain ⟨b, hb, hr⟩ := ihr nr vr (by linarith [costNonneg release release_nonneg l])
    obtain ⟨el, cl⟩ := hl.invariant release
    obtain ⟨er, cr⟩ := hr.invariant release
    rw [el, er] at hd he hz
    rw [cl, cr] at hz
    rcases cheap_closed a ha b hb hd he (by rwa [COut_join]) with hab | hba
    · exact ⟨_, hab, .straight hl hr⟩
    · exact ⟨_, hba, .flipped hl hr⟩

theorem release_unique {t : JoinTree (Fin 7)} (hv : IsValidPlan release t)
    (hz : COut release t < 54) : UpToSwap t releasePlan := by
  obtain ⟨u, hu, h⟩ := classify hv.1.1 hv.2 hz
  have hall : ∀ a ∈ cheap, a.leafSet = univ → a = releasePlan := by decide +kernel
  rwa [← hall u hu ((h.invariant release).1.symm.trans hv.1.2)]

theorem release_obstruction : Minimum release (425/8) := by
  have hz : COut release releasePlan = 425/8 := by decide +kernel
  refine ⟨⟨releasePlan, ?_, hz⟩, ?_⟩
  · simp only [releasePlan, IsValidPlan, IsFullPlan, NoCrossProducts]; decide +kernel
  · intro t h
    by_cases hlt : COut release t < 54
    · exact ((release_unique h hlt).invariant release).2.trans hz |>.ge
    · linarith

/-- At the split crossing m–r, the leaves already on the m-side must form
a prefix of [B,A]. This constraint does not prescribe either cherry. -/
def rankCut (L R : Finset (Fin 7)) : Prop :=
  (2 ∈ L → 3 ∈ R → 5 ∈ L → 6 ∈ L) ∧ (2 ∈ R → 3 ∈ L → 5 ∈ R → 6 ∈ R)

instance : DecidableRel rankCut := fun _ _ => by unfold rankCut; infer_instance

def prefixRows : List (Row 7) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({4},0), ({5},0), ({6},0),
   ({0,1},1), ({3,4},1), ({0,1,5},3/2), ({0,1,2,5},103/2), ({0,1,2,5,6},64)]

def prefixPlan : JoinTree (Fin 7) :=
  .join (.join (.join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 5)) (.leaf 2)) (.leaf 6))
    (.join (.leaf 3) (.leaf 4))

theorem release_rank_prefix :
    (∃ t, IsValidPlan release t ∧ Allowed rankCut t ∧ COut release t = 521/8) ∧
    ∀ t, IsValidPlan release t → Allowed rankCut t →
      521/8 ≤ COut release t ∧ COut release releasePlan < COut release t := by
  have hc : Closed release physical rankCut prefixRows (521/8) := by decide +kernel
  refine ⟨⟨prefixPlan, ?_⟩, ?_⟩
  · simp only [prefixPlan, IsValidPlan, IsFullPlan, NoCrossProducts, Allowed]; decide +kernel
  · intro t h a
    have lb := certify release_nonneg hc (project h a)
    exact ⟨lb, lt_of_lt_of_le (by decide +kernel : COut release releasePlan < 521/8) lb⟩

/-- Both anchors must be present for swapping leaves to preserve connectedness. -/
def releasePool (S : Finset (Fin 7)) :=
  if 1 ∈ S ∧ 2 ∈ S then [S, S.image (Equiv.swap 5 6)] else [S]

def poolRows : List (Row 7) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({4},0), ({5},0), ({6},0),
   ({0,1},1), ({3,4},1), ({0,1,5},3/2), ({0,1,2,5},53/2), ({0,1,2,6},53/2),
   ({0,1,2,3,4,5},111/4), ({0,1,2,3,4,6},111/4)]

theorem release_pooled : PoolMinimum release releasePool (223/8) ∧ (223/8 : Rat) < 425/8 := by
  have hc : Closed release releasePool free poolRows (223/8) := by decide +kernel
  refine ⟨⟨?_, fun _ => certify release_nonneg hc⟩, by norm_num⟩
  have ab : PoolDerives release releasePool free {0,1} 1 := by
    refine pooled_join (.leaf 0) (.leaf 1) ?_ ?_
      (U := {0,1}) ?_ ?_ ?_ <;> decide +kernel
  have abA : PoolDerives release releasePool free {0,1,5} (3/2) := by
    refine pooled_join ab (.leaf 5) ?_ ?_
      (U := {0,1,5}) ?_ ?_ ?_ <;> decide +kernel
  have wing : PoolDerives release releasePool free {0,1,2,5} (53/2) := by
    refine pooled_join abA (.leaf 2) ?_ ?_
      (U := {0,1,2,6}) ?_ ?_ ?_ <;> decide +kernel
  have rs : PoolDerives release releasePool free {3,4} 1 := by
    refine pooled_join (.leaf 3) (.leaf 4) ?_ ?_
      (U := {3,4}) ?_ ?_ ?_ <;> decide +kernel
  have cut : PoolDerives release releasePool free {0,1,2,3,4,5} (111/4) := by
    refine pooled_join wing rs ?_ ?_
      (U := {0,1,2,3,4,6}) ?_ ?_ ?_ <;> decide +kernel
  refine pooled_join cut (.leaf 6) ?_ ?_
    (U := univ) ?_ ?_ ?_ <;> decide +kernel


/-! ### Four-vertex obstructions
On these graphs a state is determined by the total size and the count in one
distinguished class (empty for the one-class quotient). -/

def fourReps (H S : Finset (Fin 4)) : List (Finset (Fin 4)) :=
  ((List.finRange 4).sublists.map List.toFinset).filter fun T =>
    decide (T.card = S.card ∧ (T ∩ H).card = (S ∩ H).card)

theorem mem_fourReps (H S T : Finset (Fin 4)) :
    T ∈ fourReps H S ↔ T.card = S.card ∧ (T ∩ H).card = (S ∩ H).card := by
  simp only [fourReps, List.mem_filter, decide_eq_true_eq]
  refine and_iff_right (List.mem_map.mpr ?_)
  refine ⟨(List.finRange 4).filter (fun i => decide (i ∈ T)),
    List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  ext i
  simp

def table (S : Finset (Fin 4)) : Rat :=
  if S = univ then 0 else if S = {0,1} ∨ S = {0,2,3} then 1 else 100

def star : Problem (Fin 4) := ⟨fun x y => x = 0 ∧ y ≠ 0, table⟩

def cliqueTable : Problem (Fin 4) := ⟨(· ≠ ·), table⟩

instance : DecidableRel star.Adj := by unfold star; infer_instance
instance : DecidableRel cliqueTable.Adj := by unfold cliqueTable; infer_instance

def tableRows (z : Rat) : List (Row 4) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({0,1},1), ({0,2},z), ({0,3},z),
   ({1,2},z), ({1,3},z), ({2,3},z)]

def tablePlan : JoinTree (Fin 4) :=
  .join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

theorem star_non_nesting : Minimum star 101 ∧ PoolMinimum star (fourReps {0}) 2 := by
  have hp : ∀ S, 0 ≤ star.card S := nonnegative (by decide +kernel)
  have hc : Closed star physical free (tableRows 100) 101 := by decide +kernel
  have hq : Closed star (fourReps {0}) free (tableRows 1) 2 := by decide +kernel
  refine ⟨⟨⟨tablePlan, ?_⟩, fun _ => lower hp hc⟩, ⟨?_, fun _ => certify hp hq⟩⟩
  · simp only [tablePlan, IsValidPlan, IsFullPlan, NoCrossProducts]; decide +kernel
  · have pair : PoolDerives star (fourReps {0}) free {0,1} 1 := by
      refine pooled_join (.leaf 0) (.leaf 1) (U := {0,1}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    have triple : PoolDerives star (fourReps {0}) free {0,1,2} 2 := by
      refine pooled_join pair (.leaf 2) (U := {0,2,3}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    refine pooled_join triple (.leaf 3) (U := univ) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- There are only two shapes for four leaves. With one cherry we pay for a
physical pair and an independently priced triple. With two cherries the two
pairs must form a physical matching. The root is charged in either case. -/
def matchingCosts (p : Problem (Fin 4)) : Set Rat :=
  {z | ∃ A B : Finset (Fin 4), A.card = 2 ∧ (B.card = 3 ∨ B.card = 2 ∧ Disjoint A B) ∧
        z = p.card A + p.card B + p.card univ}

theorem clique_non_nesting : Minimum cliqueTable 101 ∧
    PoolMinimum cliqueTable (fourReps ∅) 2 ∧ IsLeast (matchingCosts cliqueTable) 2 := by
  have hp : ∀ S, 0 ≤ cliqueTable.card S := nonnegative (by decide +kernel)
  have hc : Closed cliqueTable physical free (tableRows 100) 101 := by decide +kernel
  have hq : Closed cliqueTable (fourReps ∅) free (tableRows 1) 2 := by decide +kernel
  refine ⟨⟨⟨tablePlan, ?_⟩, fun _ => lower hp hc⟩, ⟨?_, fun _ => certify hp hq⟩, ?_⟩
  · simp only [tablePlan, IsValidPlan, IsFullPlan, NoCrossProducts]; decide +kernel
  · have pair : PoolDerives cliqueTable (fourReps ∅) free {0,1} 1 := by
      refine pooled_join (.leaf 0) (.leaf 1) (U := {0,1}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    have triple : PoolDerives cliqueTable (fourReps ∅) free {0,1,2} 2 := by
      refine pooled_join pair (.leaf 2) (U := {0,2,3}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    refine pooled_join triple (.leaf 3) (U := univ) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨⟨{0,1}, {0,2,3}, by decide, .inl (by decide), by decide +kernel⟩, ?_⟩
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have h : ∀ S ∈ (univ : Finset (Fin 4)).powerset,
        S.card = 2 ∨ S.card = 3 → 1 ≤ cliqueTable.card S := by decide +kernel
    have h₁ := h A (mem_powerset.mpr (subset_univ _)) (.inl hA)
    have h₂ := h B (mem_powerset.mpr (subset_univ _)) (by tauto)
    linarith [hp univ]

/-- Nonunit bases at 1,2,3; all edge selectivities are one. -/
def denseCharge (S : Finset (Fin 4)) : Rat :=
  (if 1 ∈ S then (2 : Rat) else 1) * (if 2 ∈ S then 2 else 1) * (if 3 ∈ S then 2 else 1)

def cycle : Problem (Fin 4) := ⟨fun x y => x.val % 2 ≠ y.val % 2, denseCharge⟩

def clique : Problem (Fin 4) := ⟨(· ≠ ·), denseCharge⟩

instance : DecidableRel cycle.Adj := by unfold cycle; infer_instance
instance : DecidableRel clique.Adj := by unfold clique; infer_instance

def denseRows (z : Rat) : List (Row 4) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({0,1},2), ({0,2},2), ({0,3},2),
   ({1,2},z), ({1,3},z), ({2,3},z),
   ({0,1,2},6), ({0,1,3},6), ({0,2,3},6), ({1,2,3},z + 2)]

def twoCherries : JoinTree (Fin 4) :=
  .join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))

theorem cycle_competition : Minimum cycle 14 ∧ PoolMinimum cycle (fourReps {0,2}) 12 := by
  have hp : ∀ S, 0 ≤ cycle.card S := nonnegative (by decide +kernel)
  have hc : Closed cycle physical free (denseRows 4) 14 := by decide +kernel
  have hq : Closed cycle (fourReps {0,2}) free (denseRows 2) 12 := by decide +kernel
  refine ⟨⟨⟨twoCherries, ?_⟩, fun _ => lower hp hc⟩, ⟨?_, fun _ => certify hp hq⟩⟩
  · simp only [twoCherries, IsValidPlan, IsFullPlan, NoCrossProducts]; decide +kernel
  · have l : PoolDerives cycle (fourReps {0,2}) free {0,1} 2 := by
      refine pooled_join (.leaf 0) (.leaf 1) (U := {0,1}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    have r : PoolDerives cycle (fourReps {0,2}) free {2,3} 2 := by
      refine pooled_join (.leaf 2) (.leaf 3) (U := {0,3}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    refine pooled_join l r (U := univ) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem clique_competition : Minimum clique 14 ∧ PoolMinimum clique (fourReps ∅) 12 := by
  have hp : ∀ S, 0 ≤ clique.card S := nonnegative (by decide +kernel)
  have hc : Closed clique physical free (denseRows 4) 14 := by decide +kernel
  have hq : Closed clique (fourReps ∅) free (denseRows 2) 12 := by decide +kernel
  refine ⟨⟨⟨twoCherries, ?_⟩, fun _ => lower hp hc⟩, ⟨?_, fun _ => certify hp hq⟩⟩
  · simp only [twoCherries, IsValidPlan, IsFullPlan, NoCrossProducts]; decide +kernel
  · have l : PoolDerives clique (fourReps ∅) free {0,1} 2 := by
      refine pooled_join (.leaf 0) (.leaf 1) (U := {0,1}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    have r : PoolDerives clique (fourReps ∅) free {2,3} 2 := by
      refine pooled_join (.leaf 2) (.leaf 3) (U := {0,3}) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
    refine pooled_join l r (U := univ) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-! ### Heterogeneous length-two spider
Vertex order: o,A,B,a,b. The two representatives in a histogram state are
related by simultaneously swapping A with B and a with b. -/

def shortSpider (F : Rat) : Problem (Fin 5) where
  Adj x y := (x, y) ∈ ([(0,1), (0,2), (1,3), (2,4)] : List (Fin 5 × Fin 5))
  card S := max F (
    (if 1 ∈ S then (16 : Rat) else 1) * (if 2 ∈ S then 16 else 1) *
    (if 3 ∈ S then 3 else 1) *
    (if 0 ∈ S ∧ 1 ∈ S then 1/16 else 1) *
    (if 0 ∈ S ∧ 2 ∈ S then 1/8 else 1) *
    (if 2 ∈ S ∧ 4 ∈ S then 1/2 else 1))

instance (F : Rat) : DecidableRel (shortSpider F).Adj := by unfold shortSpider; infer_instance

def branchPool (S : Finset (Fin 5)) := [S, S.image (Equiv.swap 1 2 ∘ Equiv.swap 3 4)]

def spiderRows : List (Row 5) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({4},0), ({0,1},1), ({0,2},2),
   ({0,1,3},4), ({0,2,4},3), ({0,1,2},3), ({0,1,2,4},4)]

def branchRows : List (Row 5) :=
  [({0},0), ({1},0), ({2},0), ({3},0), ({4},0), ({0,1},1), ({0,2},1),
   ({0,1,3},2), ({0,2,4},2), ({0,1,2},3), ({0,1,2,3},3), ({0,1,2,4},3)]

def shortPlan : JoinTree (Fin 5) :=
  .join (.join (.join (.join (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 4)) (.leaf 3)

theorem branch_non_nesting (F : Rat) (hF : F = 0 ∨ F = 1) :
    Minimum (shortSpider F) 7 ∧ PoolMinimum (shortSpider F) branchPool 6 := by
  have hp : ∀ S, 0 ≤ (shortSpider F).card S := fun _ =>
    le_max_of_le_left (by rcases hF with rfl | rfl <;> norm_num)
  have hc : Closed (shortSpider F) physical free spiderRows 7 := by
    rcases hF with rfl | rfl <;> decide +kernel
  have hq : Closed (shortSpider F) branchPool free branchRows 6 := by
    rcases hF with rfl | rfl <;> decide +kernel
  refine ⟨⟨⟨shortPlan, ?_⟩, fun _ => lower hp hc⟩, ⟨?_, fun _ => certify hp hq⟩⟩
  · simp only [shortPlan, IsValidPlan, IsFullPlan, NoCrossProducts]
    rcases hF with rfl | rfl <;> decide +kernel
  · have one : PoolDerives (shortSpider F) branchPool free {0,1} 1 := by
      refine pooled_join (.leaf 0) (.leaf 1) (U := {0,1}) ?_ ?_ ?_ ?_ ?_ <;>
        rcases hF with rfl | rfl <;> decide +kernel
    have two : PoolDerives (shortSpider F) branchPool free {0,2,4} 2 := by
      refine pooled_join one (.leaf 3) (U := {0,2,4}) ?_ ?_ ?_ ?_ ?_ <;>
        rcases hF with rfl | rfl <;> decide +kernel
    have three : PoolDerives (shortSpider F) branchPool free {0,1,2,4} 3 := by
      refine pooled_join two (.leaf 1) (U := {0,1,2,4}) ?_ ?_ ?_ ?_ ?_ <;>
        rcases hF with rfl | rfl <;> decide +kernel
    refine pooled_join three (.leaf 3) (U := univ) ?_ ?_ ?_ ?_ ?_ <;>
      rcases hF with rfl | rfl <;> decide +kernel

end Certificates

end JoinOrder.QuotientsAndCounterexamples

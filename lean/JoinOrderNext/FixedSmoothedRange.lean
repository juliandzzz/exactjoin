import JoinOrder.ExcessPrefix
import JoinOrderNext.FixedSmoothedRangeScale

/-!
Deterministic separation for the buffered spider (§B2). The query graph and join
occurrences are those of `JoinOrder.Model`. The perturbed products are real;
the exact rational objective is recovered when the input table represents them.
The two noise envelopes concern one realization, not its probability.
-/

namespace JoinOrder.FixedSmoothedRange

open QueryGraph ExcessPrefix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} {S : Finset V}
  {t : JoinTree V} {ℓ R m : ℕ}

abbrev Connected (p : Problem V) (S : Finset V) : Prop :=
  ((queryGraph p).induce (S : Set V)).Connected

/-- Count the actual induced query edges, not arbitrary edge slots. -/
theorem support_edges (hg : (queryGraph p).IsAcyclic) (hc : Connected p S) :
    (edgesIn (queryEdges p) S).card + 1 = S.card := by
  classical
  let G := (queryGraph p).induce (S : Set V)
  have tree : G.IsTree := ⟨hc, hg.induce _⟩
  let endpoints (e : Sym2 (S : Set V)) := (e.map Subtype.val).toFinset
  have inj : Function.Injective endpoints := by
    intro x y he
    apply Sym2.map.injective (f := Subtype.val) Subtype.val_injective
    apply Sym2.ext
    intro v
    simpa only [endpoints, Sym2.mem_toFinset] using
      (show v ∈ endpoints x ↔ v ∈ endpoints y by rw [he])
  have eq : edgesIn (queryEdges p) S = G.edgeFinset.image endpoints := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hs⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, ha, rfl⟩ := mem_queryEdges.mp he
      let u : (S : Set V) := ⟨x, hs (by simp)⟩
      let v : (S : Set V) := ⟨y, hs (by simp)⟩
      exact mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr
        (show G.Adj u v from ⟨hxy, ha⟩), Sym2.toFinset_mk_eq⟩
    · intro he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      induction f using Sym2.ind with
      | _ u v =>
        have h : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hf
        have he : endpoints s(u, v) = {u.val, v.val} := Sym2.toFinset_mk_eq
        rw [he]
        exact mem_filter.mpr ⟨mem_queryEdges.mpr ⟨u, v, h.1, h.2, rfl⟩,
          insert_subset u.property (singleton_subset_iff.mpr v.property)⟩
  rw [eq, card_image_of_injective _ inj]
  exact tree.card_edgeFinset.trans (Fintype.card_coe S)

/-- Vertex and edge data, used both for signed weights and for binary-log errors. -/
structure Coeff (V : Type*) (A : Type) where
  vertex : V → A
  edge : Finset V → A

noncomputable def total {A : Type} [AddCommMonoid A] (p : Problem V)
    (d : Coeff V A) (S : Finset V) : A :=
  (∑ v ∈ S, d.vertex v) + ∑ e ∈ edgesIn (queryEdges p) S, d.edge e

def shift (w : Coeff V ℤ) : Coeff V ℤ :=
  ⟨fun v => w.vertex v + 1, fun e => w.edge e - 1⟩

theorem support_shift (hg : (queryGraph p).IsAcyclic) (hc : Connected p S)
    (w : Coeff V ℤ) : total p (shift w) S = total p w S + 1 := by
  simp only [total, shift, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one, ← support_edges hg hc, Nat.cast_add, Nat.cast_one]
  ring

variable {w : Coeff V ℤ} {z : Coeff V ℝ}

noncomputable def noisyProduct (p : Problem V) (w : Coeff V ℤ) (z : Coeff V ℝ)
    (ℓ : ℕ) (S : Finset V) : ℝ :=
  (∏ v ∈ S, (center ℓ ((shift w).vertex v) : ℝ) * (2 : ℝ) ^ z.vertex v) *
  ∏ e ∈ edgesIn (queryEdges p) S, (center ℓ ((shift w).edge e) : ℝ) * (2 : ℝ) ^ z.edge e

noncomputable def price (p : Problem V) (w : Coeff V ℤ) (z : Coeff V ℝ)
    (ℓ : ℕ) (S : Finset V) : ℝ :=
  (2 : ℝ) ^ ((ℓ : ℝ) * total p w S + total p z S)

/-- The factor `2^ℓ` is common to all connected supports, including the root. -/
theorem noisyProduct_eq (hg : (queryGraph p).IsAcyclic) (hc : Connected p S)
    (w : Coeff V ℤ) (z : Coeff V ℝ) (ℓ : ℕ) :
    noisyProduct p w z ℓ S = (2 : ℝ) ^ ℓ * price p w z ℓ S := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h : noisyProduct p w z ℓ S =
      (2 : ℝ) ^ ((ℓ : ℝ) * total p (shift w) S + total p z S) := by
    unfold noisyProduct total
    push_cast
    simp only [mul_add, mul_sum, Real.rpow_add h2, Real.rpow_sum_of_pos h2,
      center_cast, prod_mul_distrib]
    ring
  rw [h, support_shift hg hc, price, ← Real.rpow_natCast, ← Real.rpow_add h2]
  push_cast
  ring_nf

/-- One index per join, using the existing root-inclusive postorder list. -/
abbrev Index (t : JoinTree V) := Fin (internalSupports t).length

abbrev support (t : JoinTree V) (i : Index t) : Finset V := (internalSupports t).get i

noncomputable def cost (f : Finset V → ℝ) (t : JoinTree V) : ℝ :=
  ∑ i : Index t, f (support t i)

private theorem occurrence {T : Finset V} (ht : On p T t) (hs : S ∈ internalSupports t) :
    Connected p S ∧ 2 ≤ S.card := by
  induction t generalizing T with
  | leaf v => simp [internalSupports] at hs
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    simp only [internalSupports, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact ihl hl hs
    · exact ihr hr hs
    · constructor
      · rw [← JoinTree.leafSet_join]
        exact connected_support ht.2.1 ht.2.2
      · rw [hc.1]
        obtain ⟨he, h1, h2⟩ := legalCard hc
        omega

theorem support_valid (ht : IsValidPlan p t) (i : Index t) :
    Connected p (support t i) ∧ 2 ≤ (support t i).card :=
  occurrence (on_univ_iff_valid.mpr ht) (List.get_mem _ i)

theorem index_count (ht : IsValidPlan p t) : Fintype.card (Index t) + 1 = Fintype.card V := by
  have len (s : JoinTree V) : (internalSupports s).length + 1 = s.leaves.length := by
    induction s with
    | leaf v => simp [internalSupports]
    | join l r ihl ihr => simp only [internalSupports, List.length_append,
        List.length_singleton, JoinTree.leaves_join]; omega
  rw [Fintype.card_fin, len, ← List.toFinset_card_of_nodup ht.1.1]
  change t.leafSet.card = _
  rw [ht.1.2, card_univ]

theorem cost_cast (p : Problem V) (t : JoinTree V) :
    cost (fun S => (p.card S : ℝ)) t = (COut p t : ℝ) := by
  let f := fun S => (p.card S : ℝ)
  have listEq : cost f t = ((internalSupports t).map f).sum := by
    have h := List.sum_ofFn (f := f ∘ (internalSupports t).get)
    rw [← List.map_ofFn, List.ofFn_get] at h
    exact h.symm
  rw [listEq]
  clear listEq
  induction t with
  | leaf v => simp [internalSupports]
  | join l r ihl ihr =>
    rw [internalSupports, List.map_append, List.map_append, List.sum_append,
      List.sum_append, ihl, ihr, COut_join]
    simp only [List.map_singleton, List.sum_singleton, f, Rat.cast_add]
    ring

theorem product_cost (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t)
    (w : Coeff V ℤ) (z : Coeff V ℝ) (ℓ : ℕ) :
    cost (noisyProduct p w z ℓ) t = (2 : ℝ) ^ ℓ * cost (price p w z ℓ) t := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun i _ => noisyProduct_eq hg (support_valid ht i).1 w z ℓ

/-- The extra premise for the rational bridge is not imposed on real-valued noise. -/
def Represents (p : Problem V) (w : Coeff V ℤ) (z : Coeff V ℝ) (ℓ : ℕ) : Prop :=
  ∀ S, Connected p S → 2 ≤ S.card → (p.card S : ℝ) = noisyProduct p w z ℓ S

/-- Concrete exact table for a realization given by positive rational multipliers.
Taking all multipliers to be one recovers the unperturbed dyadic construction. -/
noncomputable def rationalProblem (p : Problem V) (w : Coeff V ℤ) (q : Coeff V ℚ)
    (ℓ : ℕ) : Problem V where
  Adj := p.Adj
  card S :=
    (∏ v ∈ S, center ℓ ((shift w).vertex v) * q.vertex v) *
    ∏ e ∈ edgesIn (queryEdges p) S, center ℓ ((shift w).edge e) * q.edge e

noncomputable def logErrors (q : Coeff V ℚ) : Coeff V ℝ :=
  ⟨fun v => Real.logb 2 (q.vertex v), fun e => Real.logb 2 (q.edge e)⟩

theorem rational_represents (w : Coeff V ℤ) (q : Coeff V ℚ) (ℓ : ℕ)
    (hv : ∀ v, 0 < q.vertex v) (he : ∀ e ∈ queryEdges p, 0 < q.edge e) :
    Represents (rationalProblem p w q ℓ) w (logErrors q) ℓ := by
  intro S _ _
  change _ = noisyProduct p w (logErrors q) ℓ S
  simp only [rationalProblem, Rat.cast_mul, Rat.cast_prod, noisyProduct, logErrors]
  congr 1
  · apply prod_congr rfl
    intro v _
    rw [Real.rpow_logb (by norm_num) (by norm_num) (Rat.cast_pos.mpr (hv v))]
  · apply prod_congr rfl
    intro e h
    rw [Real.rpow_logb (by norm_num) (by norm_num) (Rat.cast_pos.mpr (he e (mem_filter.mp h).1))]

theorem cout_eq (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t)
    (hp : Represents p w z ℓ) :
    (COut p t : ℝ) = (2 : ℝ) ^ ℓ * cost (price p w z ℓ) t := by
  rw [← product_cost hg ht, ← cost_cast]
  exact sum_congr rfl fun i _ => hp _ (support_valid ht i).1 (support_valid ht i).2

/-- Simultaneous binary-log bounds. These contain no independence assumptions. -/
structure Envelopes (p : Problem V) (z : Coeff V ℝ) (ℓ R : ℕ) : Prop where
  vertex : ∀ v, |z.vertex v| ≤ (ℓ : ℝ) / 10
  edge : ∀ e ∈ queryEdges p, |z.edge e| ≤ (ℓ : ℝ) / 10
  global : ∀ S, Connected p S → |total p z S| ≤ (ℓ : ℝ) * R / 64

theorem Envelopes.local_bound (h : Envelopes p z ℓ R) (hg : (queryGraph p).IsAcyclic)
    (hc : Connected p S) : |total p z S| ≤ (2 * (S.card : ℝ) - 1) * (ℓ / 10) := by
  let E := edgesIn (queryEdges p) S
  have he : (E.card : ℝ) + 1 = S.card := by exact_mod_cast support_edges hg hc
  calc
    |total p z S| ≤ |∑ v ∈ S, z.vertex v| + |∑ e ∈ E, z.edge e| := abs_add_le _ _
    _ ≤ (∑ _v ∈ S, (ℓ : ℝ) / 10) + ∑ _e ∈ E, (ℓ : ℝ) / 10 := by
      exact add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => h.vertex v))
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => h.edge e (mem_filter.mp he).1))
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [← add_mul]
      congr 1
      linarith

/-- The two types of deterministic obstruction. It suffices to find *any* large
charge, not necessarily one known separately to contain the hub. -/
def Violation (p : Problem V) (w : Coeff V ℤ) (R : ℕ) (t : JoinTree V) : Prop :=
  ∃ S ∈ internalSupports t, (S.card = 2 ∧ 1 ≤ total p w S) ∨ (R : ℤ) ≤ 2 * total p w S

theorem violation_gt_one (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t)
    (h : Envelopes p z ℓ R) (hℓ : 0 < ℓ) (hR : 0 < R) (hv : Violation p w R t) :
    1 < cost (price p w z ℓ) t := by
  obtain ⟨S, hS, bad⟩ := hv
  have hc := (occurrence (on_univ_iff_valid.mpr ht) hS).1
  have hprice : 1 < price p w z ℓ S := by
    apply Real.one_lt_rpow (by norm_num)
    rcases bad with ⟨h2, hw⟩ | hw
    · have he := (abs_le.mp (h.local_bound hg hc)).1
      rw [h2] at he
      have hw' : (1 : ℝ) ≤ total p w S := by exact_mod_cast hw
      push_cast at he
      linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) ℓ),
        Nat.cast_pos (α := ℝ) |>.mpr hℓ]
    · have hw' : (R : ℝ) ≤ 2 * total p w S := by exact_mod_cast hw
      linarith [(abs_le.mp (h.global S hc)).1,
        mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) ℓ),
        show 0 < (ℓ : ℝ) * R by positivity]
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hS
  apply hprice.trans_le
  unfold cost
  exact single_le_sum (f := fun i : Index t => price p w z ℓ (support t i))
    (fun _ _ => by unfold price; positivity) (mem_univ i)

/-- Early charges at depth `k` have `k + 1` vertices. The long envelope already
covers all charges of weight at most `-R/8`, so they do not consume early slots. -/
noncomputable def earlyIndices (p : Problem V) (w : Coeff V ℤ) (R : ℕ) (t : JoinTree V)
    (k : ℕ) : Finset (Index t) :=
  univ.filter fun i => -(R : ℤ) < 8 * total p w (support t i) ∧ (support t i).card = k + 1

/-- Integer-only conditions on the witness plan: the initial bank and buffer
charges decrease one unit at a time, with at most `m + 1` occurrences per depth. -/
structure YesShape (p : Problem V) (w : Coeff V ℤ) (R m : ℕ) (t : JoinTree V) : Prop where
  early : ∀ S ∈ internalSupports t, -(R : ℤ) < 8 * total p w S →
    total p w S = 1 - (S.card : ℤ)
  width : ∀ k ∈ Ico 1 (Fintype.card V), (earlyIndices p w R t k).card ≤ m + 1

private theorem early_price (hg : (queryGraph p).IsAcyclic) (hc : Connected p S)
    (h : Envelopes p z ℓ R) {k : ℕ} (hk : 1 ≤ k) (hs : S.card = k + 1)
    (hw : total p w S = 1 - (S.card : ℤ)) : price p w z ℓ S ≤ ratio ℓ ^ k := by
  have he := (abs_le.mp (h.local_bound hg hc)).2
  rw [hs] at he
  rw [price, ratio, ← Real.rpow_mul_natCast (by norm_num), hw, hs]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at he ⊢
  linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) ℓ)]

private theorem late_price (hc : Connected p S) (h : Envelopes p z ℓ R)
    (hw : 8 * total p w S ≤ -(R : ℤ)) : price p w z ℓ S ≤ tailPrice ℓ R := by
  have hw' : 8 * (↑(total p w S) : ℝ) ≤ -(R : ℝ) := by exact_mod_cast hw
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [(abs_le.mp (h.global S hc)).2,
    mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) ℓ)]

/-- Finite geometric sum plus one uniform price bound for each remaining join. -/
theorem yes_cost_le_geometric (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t)
    (h : Envelopes p z ℓ R) (hy : YesShape p w R m t) :
    cost (price p w z ℓ) t ≤
      ((m : ℝ) + 1) * (∑ k ∈ Ico 1 (Fintype.card V), ratio ℓ ^ k) +
      Fintype.card V * tailPrice ℓ R := by
  let K := Ico 1 (Fintype.card V)
  let start (i : Index t) (k : ℕ) :=
    if i ∈ earlyIndices p w R t k then ratio ℓ ^ k else 0
  have hstart (i : Index t) (k : ℕ) : 0 ≤ start i k := by
    unfold start ratio
    split <;> positivity
  have htail : 0 ≤ tailPrice ℓ R := by unfold tailPrice; positivity
  have perJoin (i : Index t) :
      price p w z ℓ (support t i) ≤ (∑ k ∈ K, start i k) + tailPrice ℓ R := by
    obtain ⟨hc, hs⟩ := support_valid ht i
    by_cases hw : -(R : ℤ) < 8 * total p w (support t i)
    · let k := (support t i).card - 1
      have hk : k ∈ K := mem_Ico.mpr (by
        have := card_le_univ (support t i)
        unfold k; omega)
      have he : (support t i).card = k + 1 := by unfold k; omega
      have hi : i ∈ earlyIndices p w R t k := mem_filter.mpr ⟨mem_univ _, hw, he⟩
      apply le_add_of_le_of_nonneg _ htail
      apply le_trans _ (single_le_sum (f := start i) (fun k _ => hstart i k) hk)
      rw [show start i k = ratio ℓ ^ k by simp [start, hi]]
      exact early_price hg hc h (mem_Ico.mp hk).1 he (hy.early _ (List.get_mem _ i) hw)
    · exact le_add_of_nonneg_of_le (sum_nonneg fun k _ => hstart i k)
        (late_price hc h (le_of_not_gt hw))
  have perDepth (k : ℕ) (hk : k ∈ K) :
      (∑ i : Index t, start i k) ≤ ((m : ℝ) + 1) * ratio ℓ ^ k := by
    unfold start
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hy.width k hk)
      (by unfold ratio; positivity)
  have hn : (Fintype.card (Index t) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show Fintype.card (Index t) ≤ Fintype.card V by
      have := index_count ht; omega)
  unfold cost
  apply le_trans (sum_le_sum fun i _ => perJoin i)
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact add_le_add (sum_le_sum perDepth) (mul_le_mul_of_nonneg_right hn htail)

theorem yes_cost_lt_one (hg : (queryGraph p).IsAcyclic) (ht : IsValidPlan p t)
    (h : Envelopes p z ℓ R) (hy : YesShape p w R m t) (hℓ : 0 < ℓ)
    (hb : budget ℓ R m (Fintype.card V) < 1) : cost (price p w z ℓ) t < 1 :=
  lt_of_le_of_lt (yes_cost_le_geometric hg ht h hy)
    ((geometric_budget hℓ R m _).trans_lt hb)

/-- Finite two-sided separation for actual real products. `YesShape` is required
only on the YES witness. On NO apply the second implication to each valid plan. -/
theorem amplified_separation {a : ℕ} (ha : 0 < a) (ham : 8 * a ≤ m)
    (hN : repetitions a m ≤ Fintype.card V) (hg : (queryGraph p).IsAcyclic)
    (h : Envelopes p z (scale a (Fintype.card V)) (repetitions a m))
    (ht : IsValidPlan p t) (w : Coeff V ℤ) :
    let ℓ := scale a (Fintype.card V)
    let R := repetitions a m
    let value := cost (noisyProduct p w z ℓ) t
    (YesShape p w R m t → value < 2 ^ ℓ) ∧ (Violation p w R t → 2 ^ ℓ < value) := by
  obtain ⟨hℓ, hb⟩ := amplified_budget ha ham hN
  have hR : 0 < repetitions a m := by have := (repetitions_spec a m).2; omega
  dsimp only
  rw [product_cost hg ht]
  constructor
  · intro hy
    exact mul_lt_of_lt_one_right (by positivity) (yes_cost_lt_one hg ht h hy hℓ hb)
  · intro hv
    exact lt_mul_of_one_lt_right (by positivity) (violation_gt_one hg ht h hℓ hR hv)

/-- The optimizer need not be unique. For a real-valued optimizer the comparison
is over the unnormalized perturbed products, with no rationality restriction. -/
theorem cheaper_avoids_violation {a : ℕ} (ha : 0 < a) (ham : 8 * a ≤ m)
    (hN : repetitions a m ≤ Fintype.card V) (hg : (queryGraph p).IsAcyclic)
    (h : Envelopes p z (scale a (Fintype.card V)) (repetitions a m))
    (ht : IsValidPlan p t) (hy : YesShape p w (repetitions a m) m t)
    {u : JoinTree V} (hu : IsValidPlan p u)
    (hle : cost (noisyProduct p w z (scale a (Fintype.card V))) u ≤
      cost (noisyProduct p w z (scale a (Fintype.card V))) t) :
    ¬ Violation p w (repetitions a m) u := by
  intro hv
  have hlt := (amplified_separation ha ham hN hg h ht w).1 hy
  have hgt := (amplified_separation ha ham hN hg h hu w).2 hv
  exact (not_lt_of_ge hle) (hlt.trans hgt)

/-- Exact `COut` specialization on the rationally representable realizations. -/
theorem optimal_avoids_violation {a : ℕ} (ha : 0 < a) (ham : 8 * a ≤ m)
    (hN : repetitions a m ≤ Fintype.card V) (hg : (queryGraph p).IsAcyclic)
    (h : Envelopes p z (scale a (Fintype.card V)) (repetitions a m))
    (hp : Represents p w z (scale a (Fintype.card V)))
    (ht : IsValidPlan p t) (hy : YesShape p w (repetitions a m) m t)
    {u : JoinTree V} (hu : IsOptimalPlan p u) : ¬ Violation p w (repetitions a m) u := by
  apply cheaper_avoids_violation ha ham hN hg h ht hy hu.1
  rw [product_cost hg hu.1, product_cost hg ht, ← cout_eq hg hu.1 hp, ← cout_eq hg ht hp]
  exact Rat.cast_le.mpr (hu.2 _ ht)

end JoinOrder.FixedSmoothedRange

import JoinOrder.AlgebraComplete
import JoinOrder.XPComplete
import Mathlib.Algebra.Order.Ring.Pow

/-! Pointwise rational perturbation bounds for factorized trees, and induced floor certificates. -/

namespace JoinOrder.SmoothedBounds

open AlgebraComplete QueryGraph XPComplete Finset

variable {Rel : Type*} [Fintype Rel] [DecidableEq Rel]
  {p p' : Problem Rel} {d : Factors p} {d' : Factors p'}
  {S : Finset Rel} {t : JoinTree Rel} {σ U g : Rat}

/-- One realization of the relative multiplier box, with the same query graph and floor. -/
structure Noise (d : Factors p) (d' : Factors p') (σ : Rat) : Prop where
  graph : queryGraph p' = queryGraph p
  floor : d'.floor = d.floor
  nonneg : 0 ≤ σ
  lt_one : σ < 1
  base : ∀ v, ∃ z, 1 - σ ≤ z ∧ z ≤ 1 + σ ∧ d'.base v = z * d.base v
  edge : ∀ e ∈ queryEdges p, ∃ z, 1 - σ ≤ z ∧ z ≤ 1 + σ ∧ d'.edge e = z * d.edge e

private theorem Noise.edges (h : Noise d d' σ) : queryEdges p' = queryEdges p := by
  have mem (q : Problem Rel) (e : Finset Rel) :
      e ∈ queryEdges q ↔ ∃ x y, (queryGraph q).Adj x y ∧ e = {x, y} := by
    simp only [mem_queryEdges, queryGraph, and_assoc]
  ext e
  rw [mem, h.graph, mem]

private theorem valid_iff_of_graph (he : queryGraph p' = queryGraph p) :
    IsValidPlan p' t ↔ IsValidPlan p t := by
  have transfer {q r : Problem Rel} (eq : queryGraph q = queryGraph r) :
      ∀ {A s}, On q A s → On r A s := by
    intro A s hs
    refine ⟨hs.1, hs.2.1, ?_⟩
    induction s generalizing A with
    | leaf _ => trivial
    | join l r ihl ihr =>
      obtain ⟨hl, hr, _, hd, ⟨x, hx, y, hy, hxy⟩, _⟩ := joinChildren hs
      have adj : (queryGraph q).Adj x y :=
        ⟨fun h => disjoint_left.mp hd hx (h ▸ hy), hxy⟩
      rw [eq] at adj
      exact ⟨⟨x, hx, y, hy, adj.2⟩, ihl hl, ihr hr⟩
  rw [← on_univ_iff_valid, ← on_univ_iff_valid]
  exact ⟨transfer he, transfer he.symm⟩

private theorem factor_bound (hg : (queryGraph p).IsAcyclic) (hc : Connected p S) :
    S.card + (edgesIn (queryEdges p) S).card ≤ 2 * S.card - 1 := by
  classical
  let G := (queryGraph p).induce (S : Set Rel)
  have tree : G.IsTree := ⟨hc, hg.induce _⟩
  let endpoints (e : Sym2 (S : Set Rel)) := (e.map Subtype.val).toFinset
  have sub : edgesIn (queryEdges p) S ⊆ G.edgeFinset.image endpoints := by
    intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    obtain ⟨x, y, hxy, ha, rfl⟩ := mem_queryEdges.mp he
    let a : (S : Set Rel) := ⟨x, hs (by simp)⟩
    let b : (S : Set Rel) := ⟨y, hs (by simp)⟩
    exact mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr
      (show G.Adj a b from ⟨hxy, ha⟩), Sym2.toFinset_mk_eq⟩
  have hle := (card_le_card sub).trans card_image_le
  have hcount : G.edgeFinset.card + 1 = S.card :=
    tree.card_edgeFinset.trans (Fintype.card_coe S)
  omega

private theorem product_bounds {α : Type*} (A : Finset α) (a b : α → Rat)
    (hn : ∀ i ∈ A, 0 ≤ a i) (hs : 0 ≤ 1 - σ)
    (hz : ∀ i ∈ A, ∃ z, 1 - σ ≤ z ∧ z ≤ 1 + σ ∧ b i = z * a i) :
    (1 - σ) ^ A.card * ∏ i ∈ A, a i ≤ ∏ i ∈ A, b i ∧
    (∏ i ∈ A, b i) ≤ (1 + σ) ^ A.card * ∏ i ∈ A, a i := by
  have h (i) (hi : i ∈ A) : (1 - σ) * a i ≤ b i ∧ b i ≤ (1 + σ) * a i := by
    obtain ⟨z, hl, hu, he⟩ := hz i hi
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right hl (hn i hi), mul_le_mul_of_nonneg_right hu (hn i hi)⟩
  have hnn (i) (hi : i ∈ A) := mul_nonneg hs (hn i hi)
  simpa only [prod_mul_distrib, prod_const] using
    And.intro (prod_le_prod₀ hnn fun i hi => (h i hi).1)
      (prod_le_prod₀ (fun i hi => (hnn i hi).trans (h i hi).1) fun i hi => (h i hi).2)

private theorem Noise.raw_bounds (h : Noise d d' σ) (S : Finset Rel) :
    let k := S.card + (edgesIn (queryEdges p) S).card
    (1 - σ) ^ k * d.raw S ≤ d'.raw S ∧ d'.raw S ≤ (1 + σ) ^ k * d.raw S := by
  let A := S.disjSum (edgesIn (queryEdges p) S)
  have hn : ∀ i ∈ A, 0 ≤ Sum.elim d.base d.edge i := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨v, _, rfl⟩ | ⟨e, he, rfl⟩
    · exact d.base_nn v
    · exact d.edge_nn e (mem_filter.mp he).1
  have hb := product_bounds A (Sum.elim d.base d.edge) (Sum.elim d'.base d'.edge)
    hn (sub_nonneg.mpr h.lt_one.le) (by
      intro i hi
      rcases mem_disjSum.mp hi with ⟨v, _, rfl⟩ | ⟨e, he, rfl⟩
      · exact h.base v
      · exact h.edge e (mem_filter.mp he).1)
  unfold Factors.raw
  rw [h.edges]
  simpa only [A, card_disjSum, prod_disjSum, Sum.elim_inl, Sum.elim_inr] using hb

/-- Sharp support-size envelopes clamp the perturbed raw product, not the inputs. -/
theorem Noise.support_bounds (h : Noise d d' σ) (hg : (queryGraph p).IsAcyclic)
    (hc : Connected p S) :
    max d.floor ((1 - σ) ^ (2 * S.card - 1) * d.raw S) ≤ p'.card S ∧
    p'.card S ≤ max d.floor ((1 + σ) ^ (2 * S.card - 1) * d.raw S) := by
  have hk := factor_bound hg hc
  obtain ⟨hl, hu⟩ := h.raw_bounds S
  rw [d'.card_eq, h.floor]
  have hlpow := pow_le_pow_of_le_one (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.nonneg) hk
  have hupow := pow_le_pow_right₀ (le_add_of_nonneg_right h.nonneg : 1 ≤ 1 + σ) hk
  exact ⟨max_le_max le_rfl ((mul_le_mul_of_nonneg_right hlpow (d.raw_nn S)).trans hl),
    max_le_max le_rfl (hu.trans (mul_le_mul_of_nonneg_right hupow (d.raw_nn S)))⟩

private theorem scaled_bounds (h : Noise d d' σ) (hg : (queryGraph p).IsAcyclic)
    (hc : Connected p S) {m : ℕ} (hm : 2 * S.card - 1 ≤ m) :
    (1 - σ) ^ m * p.card S ≤ p'.card S ∧ p'.card S ≤ (1 + σ) ^ m * p.card S := by
  obtain ⟨hl, hu⟩ := h.support_bounds hg hc
  have h₀ := sub_nonneg.mpr h.lt_one.le
  have h₁ := sub_le_self 1 h.nonneg
  have h₂ : (1 : Rat) ≤ 1 + σ := le_add_of_nonneg_right h.nonneg
  rw [d.card_eq, mul_max_of_nonneg _ _ (pow_nonneg h₀ m),
    mul_max_of_nonneg _ _ (pow_nonneg (zero_le_one.trans h₂) m)]
  refine ⟨le_trans (max_le_max ?_ ?_) hl, hu.trans (max_le_max ?_ ?_)⟩
  · exact mul_le_of_le_one_left d.floor_nn (pow_le_one₀ h₀ h₁)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₀ h₁ hm) (d.raw_nn S)
  · exact le_mul_of_one_le_left d.floor_nn (one_le_pow₀ h₂)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ hm) (d.raw_nn S)

/-- Uniform degree `2n - 1` bounds for every connected support, with any fixed floor. -/
theorem smoothed_card_bounds (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    (hc : Connected p S) :
    (1 - σ) ^ (2 * Fintype.card Rel - 1) * p.card S ≤ p'.card S ∧
    p'.card S ≤ (1 + σ) ^ (2 * Fintype.card Rel - 1) * p.card S :=
  scaled_bounds h hg.isAcyclic hc (by have := card_le_univ S; omega)

private theorem cost_le {q r : Problem Rel} {a b : Rat}
    (h : ∀ X, Connected p X → a * q.card X ≤ b * r.card X) (ht : On p S t) :
    a * COut q t ≤ b * COut r t := by
  induction t generalizing S with
  | leaf _ => simp
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := joinChildren ht
    have hc := h _ (connected_support ht.2.1 ht.2.2)
    rw [JoinTree.leafSet_join] at hc
    simp only [COut_join, mul_add]
    exact add_le_add (add_le_add hc (ihl hl)) (ihr hr)

/-- Summing the uniform envelopes over a fixed valid topology includes the root. -/
theorem smoothed_cost_bounds (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    (ht : IsValidPlan p t) :
    (1 - σ) ^ (2 * Fintype.card Rel - 1) * COut p t ≤ COut p' t ∧
    COut p' t ≤ (1 + σ) ^ (2 * Fintype.card Rel - 1) * COut p t := by
  have hon := on_univ_iff_valid.mpr ht
  constructor
  · rw [← one_mul (COut p' t)]
    exact cost_le (fun _ hc => by rw [one_mul]; exact (smoothed_card_bounds h hg hc).1) hon
  · rw [← one_mul (COut p' t)]
    exact cost_le (fun _ hc => by rw [one_mul]; exact (smoothed_card_bounds h hg hc).2) hon

private theorem gap_envelopes {m : ℕ} (hm : 0 < m) (hσ : 0 ≤ σ) (h1 : σ < 1)
    (hg : 0 < g) (hU : g < U) (hrad : σ ≤ g / (m * (U + g))) :
    (1 + σ) ^ m * (U - g) ≤ U ∧ U ≤ (1 - σ) ^ m * (U + g) := by
  have hU₀ := hg.trans hU
  have hlow := sub_nonneg.mpr h1.le
  have hrad' := (le_div_iff₀ (by positivity)).mp hrad
  have hbern : 1 - m * σ ≤ (1 - σ) ^ m := by
    simpa only [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (show -2 ≤ -σ by linarith) m
  have hno : U ≤ (1 - σ) ^ m * (U + g) := by
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hbern (by positivity : 0 ≤ U + g))
  have hrec : (1 + σ) ^ m * (1 - σ) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) hlow) (by nlinarith [sq_nonneg σ])
  have hyes : U - g ≤ (1 - σ) ^ m * U := by
    have hpow : (1 - σ) ^ m ≤ 1 := pow_le_one₀ hlow (by linarith)
    linarith [mul_le_mul_of_nonneg_right hpow hg.le]
  refine ⟨(mul_le_mul_of_nonneg_left hyes (by positivity : 0 ≤ (1 + σ) ^ m)).trans ?_, hno⟩
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hU₀.le hrec

/-- The rational radius `g / (m * (U + g))`, `m = 2n - 1`, preserves strict gaps
on both sides of `U` for each valid plan, including at the boundary of the box. -/
theorem smoothed_gap_transfer (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    (hpos : 0 < g) (hU : g < U) (hrad : σ ≤ g / ((2 * Fintype.card Rel - 1 : ℕ) * (U + g)))
    (ht : IsValidPlan p t) :
    IsValidPlan p' t ∧ (COut p t < U - g → COut p' t < U) ∧
      (U + g < COut p t → U < COut p' t) := by
  have hn := Fintype.card_pos_iff.mpr hg.connected.nonempty
  have hm : 0 < 2 * Fintype.card Rel - 1 := by omega
  obtain ⟨hyes, hno⟩ := gap_envelopes hm h.nonneg h.lt_one hpos hU hrad
  obtain ⟨hl, hu⟩ := smoothed_cost_bounds h hg ht
  refine ⟨(valid_iff_of_graph h.graph).mpr ht, fun hx => ?_, fun hx => ?_⟩
  · have hp : (0 : Rat) < 1 + σ := add_pos_of_pos_of_nonneg zero_lt_one h.nonneg
    exact hu.trans_lt ((mul_lt_mul_of_pos_left hx (pow_pos hp _)).trans_le hyes)
  · exact hno.trans_lt ((mul_lt_mul_of_pos_left hx (pow_pos (sub_pos.mpr h.lt_one) _)).trans_le hl)

/-- A strict YES witness transfers, and a uniform NO gap excludes every noisy plan. -/
theorem smoothed_decision (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    (hpos : 0 < g) (hU : g < U) (hrad : σ ≤ g / ((2 * Fintype.card Rel - 1 : ℕ) * (U + g))) :
    ((∃ t, IsValidPlan p t ∧ COut p t < U - g) → ∃ t, IsValidPlan p' t ∧ COut p' t < U) ∧
    ((∀ t, IsValidPlan p t → U + g < COut p t) → ∀ t, IsValidPlan p' t → U < COut p' t) := by
  constructor
  · rintro ⟨t, ht, hcost⟩
    obtain ⟨ht', hy, _⟩ := smoothed_gap_transfer h hg hpos hU hrad ht
    exact ⟨t, ht', hy hcost⟩
  · intro hn t ht'
    have ht := (valid_iff_of_graph h.graph).mp ht'
    exact (smoothed_gap_transfer h hg hpos hU hrad ht).2.2 (hn t ht)

/-! ## Proper budgets and disjoint edge pairs -/

/-- Reprice the same graph by the upper end of each support-size envelope. -/
private noncomputable def upperProblem (d : Factors p) (σ : Rat) : Problem Rel :=
  { p with card := fun S => max d.floor ((1 + σ) ^ (2 * S.card - 1) * d.raw S) }

/-- The upper bill `d₊` sums the two child costs, omitting only the root. Each internal
support uses its own degree `2|S| - 1` before the fixed floor is applied. -/
noncomputable def properUpper (d : Factors p) (σ : Rat) : JoinTree Rel → Rat
  | .leaf _ => 0
  | .join l r => COut (upperProblem d σ) l + COut (upperProblem d σ) r

/-- Any cap no worse than the perturbed fixed topology has proper budget at most `d₊`. -/
theorem Noise.proper_bound (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    (ht : IsValidPlan p t) (hcap : U ≤ COut p' t) :
    U - p'.card univ ≤ properUpper d σ t := by
  have bound {X s} (hs : On p X s) : COut p' s ≤ COut (upperProblem d σ) s := by
    rw [← one_mul (COut p' s), ← one_mul (COut (upperProblem d σ) s)]
    refine cost_le (fun _ hc => ?_) hs
    simp only [one_mul]
    exact (h.support_bounds hg.isAcyclic hc).2
  cases t with
  | leaf _ =>
    rw [properUpper]
    rw [COut_leaf] at hcap
    exact sub_nonpos.mpr (hcap.trans (d'.card_nn univ))
  | join l r =>
    obtain ⟨hl, hr, hleg⟩ := joinChildren (on_univ_iff_valid.mpr ht)
    rw [COut_join, hleg.1] at hcap
    have hsum : COut p' l + COut p' r ≤ properUpper d σ (.join l r) :=
      add_le_add (bound hl) (bound hr)
    linarith

private theorem edge_lower (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
    {e : Finset Rel} (he : e ∈ queryEdges p) : (1 - σ) ^ 3 * p.card e ≤ p'.card e := by
  have hc : Connected p e := by
    obtain ⟨x, y, hxy, ha, rfl⟩ := mem_queryEdges.mp he
    rw [Connected, coe_insert, coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj ⟨hxy, ha⟩
  exact (scaled_bounds h hg.isAcyclic hc (m := 3) (by rw [queryEdges_card he])).1

section SingleCherry

variable {L₂ : Rat} (h : Noise d d' σ) (hg : (queryGraph p).IsTree)
  (ht : IsValidPlan p t) (hcap : U ≤ COut p' t)
  (hpair : ∀ e ∈ queryEdges p, ∀ f ∈ queryEdges p, Disjoint e f → L₂ ≤ p.card e + p.card f)
  (hcert : properUpper d σ t ≤ (1 - σ) ^ 3 * L₂)

include h hg ht hcap hpair hcert

/-- If the discounted pair lower bound covers `d₊`, every matching strictly within the
noisy proper budget contains at most one edge. The pair bound is vacuous on a star. -/
theorem noise_robust_matching {M : Finset (Finset Rel)}
    (hm : MatchingOn (queryGraph p') univ M)
    (ha : (∑ e ∈ M, p'.card e) < U - p'.card univ) : M.card ≤ 1 := by
  rw [h.graph] at hm
  have edge {e} (he : e ∈ M) : e ∈ queryEdges p := by
    obtain ⟨x, _, y, _, hadj, rfl⟩ := hm.1 e he
    exact mem_queryEdges.mpr ⟨x, y, hadj.1, hadj.2, rfl⟩
  by_contra! hmany
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp hmany
  have he' := edge he
  have hf' := edge hf
  have hsub : ({e, f} : Finset (Finset Rel)) ⊆ M :=
    insert_subset_iff.mpr ⟨he, singleton_subset_iff.mpr hf⟩
  apply ha.not_ge
  calc
    U - p'.card univ ≤ properUpper d σ t := h.proper_bound hg ht hcap
    _ ≤ (1 - σ) ^ 3 * L₂ := hcert
    _ ≤ (1 - σ) ^ 3 * (p.card e + p.card f) :=
      mul_le_mul_of_nonneg_left (hpair e he' f hf' (hm.2 he hf hne))
        (pow_nonneg (sub_nonneg.mpr h.lt_one.le) _)
    _ ≤ p'.card e + p'.card f := by
      rw [mul_add]
      exact add_le_add (edge_lower h hg he') (edge_lower h hg hf')
    _ = ∑ x ∈ ({e, f} : Finset (Finset Rel)), p'.card x := (sum_pair hne).symm
    _ ≤ ∑ x ∈ M, p'.card x := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => d'.card_nn x)

/-- The same certificate bounds the executable strict matching budget `hD` by one. -/
theorem noise_robust_single_cherry [DecidableRel p'.Adj] : hD p' U ≤ 1 := by
  rcases hD_attained p' U with hz | ⟨M, hm⟩
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨hsize, hmatch, hcost⟩ := mem_affordableAt.mp hm
  rw [← hsize]
  exact noise_robust_matching h hg ht hcap hpair hcert hmatch (by linarith)

end SingleCherry

/-! ## Induced versus global floor certificates -/

/-- Minimum raw product of a connected subset of `S` containing `u`. The singleton
witness makes the filtered powerset nonempty even when `S` is disconnected. -/
noncomputable def inducedMin (d : Factors p) (S : Finset Rel) (u : Rel) (hu : u ∈ S) : Rat := by
  classical
  refine (S.powerset.filter fun T => u ∈ T ∧ Connected p T).inf' ?_ d.raw
  have hs : Connected p {u} := by
    rw [← JoinTree.leafSet_leaf]
    exact connected_support (p := p) (t := .leaf u) (by simp) trivial
  exact ⟨{u}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu), by simp, hs⟩⟩

private theorem le_inducedMin_iff {u : Rel} (hu : u ∈ S) {z : Rat} :
    z ≤ inducedMin d S u hu ↔ ∀ T ⊆ S, u ∈ T → Connected p T → z ≤ d.raw T := by
  classical
  unfold inducedMin
  constructor
  · intro h T hT huT hc
    exact h.trans (inf'_le d.raw (mem_filter.mpr ⟨mem_powerset.mpr hT, huT, hc⟩))
  · intro h
    apply le_inf'
    intro T ht
    obtain ⟨hT, huT, hc⟩ := mem_filter.mp ht
    exact h T (mem_powerset.mp hT) huT hc

/-- Restricting the region can only raise the minimum at a retained vertex. -/
theorem inducedMin_antitone (d : Factors p) {V : Finset Rel} (h : S ⊆ V) {u : Rel} (hu : u ∈ S) :
    inducedMin d V u (h hu) ≤ inducedMin d S u hu := by
  rw [le_inducedMin_iff]
  exact fun T hT => (le_inducedMin_iff (d := d) (h hu)).mp le_rfl T (hT.trans h)

/-- On forests the finite minimum over the whole graph equals the two-pass message value. -/
theorem inducedMin_univ (m : Messages d) (hg : (queryGraph p).IsAcyclic) (u : Rel) :
    inducedMin d univ u (mem_univ _) = m.pMin u := by
  obtain ⟨T, hc, hu, he⟩ := m.pMin_attained hg u
  apply le_antisymm
  · exact ((le_inducedMin_iff (d := d) (mem_univ u)).mp le_rfl T (subset_univ T) hu hc).trans_eq
      he.symm
  · exact (le_inducedMin_iff _).mpr fun _ _ hv hc => m.pMin_le_raw hg hc hv

/-- The induced mask covers `S` exactly when all its connected subsets clear the floor. -/
theorem induced_floor_free_iff :
    (∀ u (hu : u ∈ S), d.floor ≤ inducedMin d S u hu) ↔
    ∀ T ⊆ S, Connected p T → d.floor ≤ d.raw T := by
  constructor
  · intro h T hT hc
    obtain ⟨⟨u, hu⟩⟩ := hc.nonempty
    exact (le_inducedMin_iff _).mp (h u (hT hu)) T hT hu hc
  · intro h u hu
    exact (le_inducedMin_iff hu).mpr fun T hT _ hc => h T hT hc

/-- Global mask inclusion suffices: the floor never changes a connected charge inside `S`. -/
theorem induced_floor_free_of_global
    (h : ∀ u ∈ S, d.floor ≤ inducedMin d univ u (mem_univ _))
    {T : Finset Rel} (hT : T ⊆ S) (hc : Connected p T) :
    d.floor ≤ d.raw T ∧ p.card T = d.raw T := by
  have hlocal : ∀ u (hu : u ∈ S), d.floor ≤ inducedMin d S u hu :=
    fun u hu => (h u hu).trans (inducedMin_antitone d (subset_univ S) hu)
  have hraw := induced_floor_free_iff.mp hlocal T hT hc
  exact ⟨hraw, (d.card_eq T).trans (max_eq_right hraw)⟩

end JoinOrder.SmoothedBounds

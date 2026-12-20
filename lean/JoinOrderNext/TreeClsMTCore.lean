module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Leaf codes and edge boundaries for the maximum-touch core

We work in the core tree itself. Connected sets include singletons. Forest
edge counts imply that a connected set containing all tips contains the
whole subtree. The same degree sums control leaves and port boundaries.
-/

namespace JoinOrder.TreeClsMT.Core

open Finset SimpleGraph

variable {V : Type*} {K : SimpleGraph V} [DecidableRel K.Adj]
  {W T : Finset V} {c : ℕ}

/-- The nonempty connected induced sets used as state supports. -/
abbrev Connected (K : SimpleGraph V) (W : Finset V) : Prop :=
  (K.induce (W : Set V)).Connected

/-- Neighbors of `v` in `W`; `v` need not itself belong to `W`. -/
def degreeIn (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) (v : V) : ℕ :=
  (W.filter (K.Adj v)).card

/-- Degree-one vertices in the induced graph, in ambient vertex coordinates. -/
def leaves (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) : Finset V :=
  W.filter fun v => degreeIn K W v = 1

/-- A singleton is encoded by its sole vertex; otherwise the code consists of leaves. -/
def tips (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) : Finset V :=
  W.filter fun v => degreeIn K W v ≤ 1

private theorem sum_degreeIn_comm (K : SimpleGraph V) [DecidableRel K.Adj] (S T : Finset V) :
    ∑ v ∈ S, degreeIn K T v = ∑ w ∈ T, degreeIn K S w := by
  simp only [degreeIn, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr (K.adj_comm _ _) rfl rfl

theorem degreeIn_eq_degree_induce (K : SimpleGraph V) [DecidableRel K.Adj]
    (W : Finset V) (v : (W : Set V)) :
    degreeIn K W v = (K.induce (W : Set V)).degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype (· ∈ (W : Set V)))]
  unfold degreeIn
  apply congrArg Finset.card
  ext w
  simp [and_comm]

private theorem sum_degreeIn (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) :
    ∑ v ∈ W, degreeIn K W v = 2 * (K.induce (W : Set V)).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_coe_sort]
  exact sum_congr rfl fun v _ => degreeIn_eq_degree_induce K W v

private theorem sum_degreeIn_tree (hK : K.IsAcyclic) (hW : Connected K W) :
    (∑ v ∈ W, degreeIn K W v) + 2 = 2 * W.card := by
  have h : (K.induce (W : Set V)).IsTree := ⟨hW, hK.induce _⟩
  have he := h.card_edgeFinset.trans (Fintype.card_coe W)
  rw [sum_degreeIn, ← he]
  omega

private theorem sum_degreeIn_forest (hK : K.IsAcyclic) (hW : W.Nonempty) :
    (∑ v ∈ W, degreeIn K W v) + 2 ≤ 2 * W.card := by
  classical
  have := hW.to_subtype
  obtain ⟨F, hF, _, ht⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top
    (hK.induce (W : Set V))
  have he := ht.card_edgeFinset.trans (Fintype.card_coe W)
  have hle := card_le_card (edgeFinset_subset_edgeFinset.mpr hF)
  rw [sum_degreeIn, ← he]
  omega

theorem tips_eq_leaves (hW : Connected K W) (hn : 2 ≤ W.card) :
    tips K W = leaves K W := by
  have : Nontrivial (W : Set V) := Fintype.one_lt_card_iff_nontrivial.mp
    ((Fintype.card_coe W).symm ▸ show 1 < W.card from hn)
  ext v
  simp only [tips, leaves, mem_filter, and_congr_right_iff]
  intro hv
  have hp := hW.preconnected.degree_pos_of_nontrivial ⟨v, hv⟩
  rw [← degreeIn_eq_degree_induce] at hp
  change 0 < degreeIn K W v at hp
  omega

private theorem induced_excess (hK : K.IsTree) (hW : Connected K W) :
    ∑ v ∈ W, ((degreeIn K W v : ℤ) - 2) = -2 := by
  have h := sum_degreeIn_tree hK.isAcyclic hW
  rw [sum_sub_distrib, ← Nat.cast_sum, sum_const, nsmul_eq_mul]
  omega

private theorem tips_nonempty (hK : K.IsTree) (hW : Connected K W) :
    (tips K W).Nonempty := by
  by_contra hn
  have h : (∑ _v ∈ W, 2) ≤ ∑ v ∈ W, degreeIn K W v := by
    apply sum_le_sum
    intro v hv
    exact lt_of_not_ge fun hl => hn ⟨v, mem_filter.mpr ⟨hv, hl⟩⟩
  rw [sum_const, smul_eq_mul] at h
  have := sum_degreeIn_tree hK.isAcyclic hW
  omega

private theorem degreeIn_univ [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj] (v : V) :
    degreeIn K univ v = K.degree v := by
  rw [← card_neighborFinset_eq_degree]
  unfold degreeIn
  apply congrArg Finset.card
  ext w
  simp

variable [DecidableEq V]

private theorem degreeIn_union (K : SimpleGraph V) [DecidableRel K.Adj]
    (h : Disjoint W T) (v : V) :
    degreeIn K (W ∪ T) v = degreeIn K W v + degreeIn K T v := by
  rw [degreeIn, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

/-- In a forest, adding a nonempty disjoint set `W` to a tree `T` leaves the
average degree on the new vertices strictly below two, even counting edges to `T`. -/
private theorem sum_new_degree_lt (hK : K.IsAcyclic) (hT : Connected K T)
    (hW : W.Nonempty) (hd : Disjoint W T) :
    (∑ v ∈ W, degreeIn K (W ∪ T) v) < 2 * W.card := by
  have hu := sum_degreeIn_forest hK (hW.mono (subset_union_left (s₂ := T)))
  rw [sum_union hd, card_union_of_disjoint hd] at hu
  simp_rw [degreeIn_union K hd, sum_add_distrib] at hu ⊢
  rw [sum_degreeIn_comm K T W] at hu
  have := sum_degreeIn_tree hK hT
  have := sum_degreeIn_forest hK hW
  omega

/-- Every connected set spanning the tips must include the whole subtree. -/
theorem subset_of_tips_subset (hK : K.IsAcyclic) (hT : Connected K T)
    (ht : tips K W ⊆ T) : W ⊆ T := by
  by_contra hn
  obtain ⟨x, hx, hxt⟩ := not_subset.mp hn
  have hd : (W \ T).Nonempty := ⟨x, mem_sdiff.mpr ⟨hx, hxt⟩⟩
  apply (sum_new_degree_lt hK hT hd sdiff_disjoint).not_ge
  rw [sdiff_union_self_eq_union, mul_comm, ← sum_const_nat (f := fun _ => 2) (fun _ _ => rfl)]
  apply sum_le_sum
  intro v hv
  obtain ⟨hw, hnt⟩ := mem_sdiff.mp hv
  have hv : 1 < degreeIn K W v := lt_of_not_ge fun h => hnt (ht (mem_filter.mpr ⟨hw, h⟩))
  exact hv.trans_le (card_le_card (filter_subset_filter _ subset_union_left))

theorem eq_of_tips_eq (hK : K.IsTree) (hW : Connected K W) (hT : Connected K T)
    (he : tips K W = tips K T) : W = T := by
  exact Subset.antisymm (subset_of_tips_subset hK.isAcyclic hT (he ▸ filter_subset _ _))
    (subset_of_tips_subset hK.isAcyclic hW (he.symm ▸ filter_subset _ _))

/-- A nonsingleton connected induced subset is determined by its leaves. -/
theorem eq_of_leaves_eq (hK : K.IsTree) (hW : Connected K W) (hT : Connected K T)
    (hw : 2 ≤ W.card) (he : leaves K W = leaves K T) : W = T := by
  rw [← tips_eq_leaves hW hw] at he
  have ht : 2 ≤ T.card := by
    obtain ⟨v, hv⟩ := tips_nonempty hK hW
    obtain ⟨hvT, hd⟩ := mem_filter.mp (show v ∈ leaves K T from he ▸ hv)
    have hlt := (K.induce (T : Set V)).degree_lt_card_verts ⟨v, hvT⟩
    rw [← degreeIn_eq_degree_induce] at hlt
    exact hd.symm.trans_lt (hlt.trans_eq (Fintype.card_coe T))
  rw [← tips_eq_leaves hT ht] at he
  exact eq_of_tips_eq hK hW hT he

private theorem exists_tuple (hS : W.Nonempty) (h : W.card ≤ c) :
    ∃ f : Fin c → V, univ.image f = W := by
  have := hS.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin c) by simpa using h)
  refine ⟨Subtype.val ∘ Function.invFun e, ?_⟩
  rw [← image_image, image_univ_of_surjective (Function.invFun_surjective e.injective)]
  ext v
  simp

variable [Fintype V]

/-- Even on an arbitrary subset of vertices, the degree excess is at most `c - 2`.
In a nontrivial tree only leaves contribute negatively to the omitted sum. -/
theorem degree_excess_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (W : Finset V) :
    ∑ v ∈ W, ((K.degree v : ℤ) - 2) ≤ (c : ℤ) - 2 := by
  by_cases hn : 1 < Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    have hcomp : -((Wᶜ.filter fun v => K.degree v = 1).card : ℤ) ≤
        ∑ v ∈ Wᶜ, ((K.degree v : ℤ) - 2) := by
      rw [card_filter, Nat.cast_sum, ← sum_neg_distrib]
      apply sum_le_sum
      intro v _
      have := hK.preconnected.degree_pos_of_nontrivial v
      split <;> omega
    have hcount := (card_le_card (filter_subset_filter (fun v => K.degree v = 1)
      (subset_univ Wᶜ))).trans hl
    have hsum := sum_add_sum_compl W (fun v => (K.degree v : ℤ) - 2)
    conv_rhs at hsum =>
      rw [sum_sub_distrib, ← Nat.cast_sum, sum_const, nsmul_eq_mul, card_univ,
        sum_degrees_eq_twice_card_edges]
    have he := hK.card_edgeFinset
    omega
  · refine le_trans (sum_nonpos ?_) (show (0 : ℤ) ≤ (c : ℤ) - 2 by omega)
    intro v _
    have := K.degree_lt_card_verts v
    omega

/-- Removing the tips from the induced degree sum exposes at least one unit of
excess per tip, less the universal tree deficit of two. -/
theorem card_tips_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hW : Connected K W) :
    (tips K W).card ≤ c := by
  have hs := sum_sdiff (f := fun v => (degreeIn K W v : ℤ) - 2)
    (show tips K W ⊆ W from filter_subset _ _)
  rw [induced_excess hK hW] at hs
  have ht : (∑ v ∈ tips K W, ((degreeIn K W v : ℤ) - 2)) ≤
      ∑ _v ∈ tips K W, (-1 : ℤ) := by
    apply sum_le_sum
    intro v hv
    have h : degreeIn K W v ≤ 1 := (mem_filter.mp hv).2
    omega
  rw [sum_const, nsmul_eq_mul] at ht
  have hr : (∑ v ∈ W \ tips K W, ((degreeIn K W v : ℤ) - 2)) ≤ (c : ℤ) - 2 := by
    refine le_trans (sum_le_sum ?_) (degree_excess_le hK hc hl _)
    intro v _
    have h : degreeIn K W v ≤ degreeIn K univ v :=
      card_le_card (filter_subset_filter _ (subset_univ W))
    rw [degreeIn_univ] at h
    omega
  omega

theorem card_leaves_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hW : Connected K W) :
    (leaves K W).card ≤ c := by
  refine le_trans (card_le_card ?_) (card_tips_le hK hc hl hW)
  intro v hv
  obtain ⟨hw, hd⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hw, hd.le⟩

open scoped Classical in
/-- Pad each nonempty tip set by repetition to obtain a length-`c` code.
Thus there are at most `N^c` connected sets, including singletons. -/
theorem card_connected_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) :
    (univ.filter (Connected K)).card ≤ Fintype.card V ^ c := by
  let codes := univ.image fun f : Fin c → V => univ.image f
  calc
    _ ≤ codes.card := by
      apply card_le_card_of_injOn (tips K)
      · intro W hW
        have h : Connected K W := (mem_filter.mp hW).2
        obtain ⟨f, hf⟩ := exists_tuple (tips_nonempty hK h) (card_tips_le hK hc hl h)
        exact mem_image.mpr ⟨f, mem_univ _, hf⟩
      · intro W hW T hT he
        exact eq_of_tips_eq hK (mem_filter.mp hW).2 (mem_filter.mp hT).2 he
    _ ≤ (univ : Finset (Fin c → V)).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]

/-! ## Total edge boundary and disjoint families -/

/-- Each crossing edge occurs once, oriented from its inside to its outside endpoint. -/
def boundary (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) : Finset (V × V) :=
  (W ×ˢ Wᶜ).filter fun e => K.Adj e.1 e.2

theorem mem_boundary {v w : V} :
    (v, w) ∈ boundary K W ↔ v ∈ W ∧ w ∉ W ∧ K.Adj v w := by
  simp [boundary, and_assoc]

/-- Decompose the incident degrees into internal incidences and crossings. -/
private theorem degree_sum_split (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) :
    ∑ v ∈ W, K.degree v = (∑ v ∈ W, degreeIn K W v) + (boundary K W).card := by
  have h : (boundary K W).card = ∑ v ∈ W, degreeIn K Wᶜ v := by
    simp only [boundary, card_filter, sum_product, degreeIn]
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← degreeIn_union K (show Disjoint W Wᶜ from disjoint_compl_right), union_compl,
    degreeIn_univ]

theorem card_boundary_eq (hK : K.IsTree) (hW : Connected K W) :
    ((boundary K W).card : ℤ) = 2 + ∑ v ∈ W, ((K.degree v : ℤ) - 2) := by
  have h := sum_degreeIn_tree hK.isAcyclic hW
  rw [sum_sub_distrib, ← Nat.cast_sum, degree_sum_split, sum_const, nsmul_eq_mul]
  omega

/-- The budget is for all crossing edges combined, independent of branch orientation. -/
theorem card_boundary_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hW : Connected K W) :
    (boundary K W).card ≤ c := by
  have := degree_excess_le hK hc hl W
  have := card_boundary_eq hK hW
  omega

/-- Dummy indices are outside endpoints of a subset of crossing edges. -/
theorem card_J_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hW : Connected K W)
    {J : Finset V} (hJ : ∀ j ∈ J, j ∉ W ∧ ∃ v ∈ W, K.Adj v j) : J.card ≤ c := by
  have hs : J ⊆ (boundary K W).image Prod.snd := by
    intro j hj
    obtain ⟨hout, v, hv, he⟩ := hJ j hj
    exact mem_image.mpr ⟨(v, j), mem_boundary.mpr ⟨hv, hout, he⟩, rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_boundary_le hK hc hl hW))

variable {k : ℕ} {R : Fin k → Finset V}

/-- An edge joining two regions is counted in both of their boundaries. -/
theorem sum_card_boundary_eq (hK : K.IsTree) (hR : ∀ i, Connected K (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) :
    (∑ i, ((boundary K (R i)).card : ℤ)) =
      2 * k + ∑ v ∈ univ.biUnion R, ((K.degree v : ℤ) - 2) := by
  have h : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint R :=
    fun _ _ _ _ hne => hd hne
  simp_rw [fun i => card_boundary_eq hK (hR i)]
  rw [sum_add_distrib, sum_biUnion h, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, mul_comm]

/-- The number of labeled boundary edges for `k` disjoint port supports. -/
theorem sum_card_boundary_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hR : ∀ i, Connected K (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) :
    (∑ i, ((boundary K (R i)).card : ℤ)) ≤ 2 * k + (c : ℤ) - 2 := by
  rw [sum_card_boundary_eq hK hR hd]
  have := degree_excess_le hK hc hl (univ.biUnion R)
  omega

end JoinOrder.TreeClsMT.Core

module

public import JoinOrderNext.TreeClsGraphCore

@[expose] public section

/-!
# Counting leaf-symmetric states

A connected support is encoded by a root in it and the last supported vertex on each
root-to-leaf path. Only anchors contribute nontrivial multiplicities to each support.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The nonempty vertex sets inducing connected subgraphs. -/
def connectedSupports (K : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun S => S.Nonempty ∧ (K.induce (S : Set V)).Connected

/-- For each connected core support, independently choose a pendant multiplicity
between zero and the number of pendants at each included vertex. -/
def leafStateCount (G : SimpleGraph V) : ℕ :=
  ∑ S ∈ connectedSupports (coreGraph G), ∏ v ∈ S, (pendantCount G v + 1)

section SupportCode

variable {K : SimpleGraph V}

private def route (h : K.IsTree) (r v : V) : K.Path r v :=
  (h.connected r v).some.toPath

/-- Maximize the length of a root path passing through `x`. The only possible
neighbor of its endpoint is the penultimate vertex. -/
private theorem exists_leaf_through (h : K.IsTree) {r x : V} (hne : x ≠ r) :
    ∃ a : V, K.degree a = 1 ∧ x ∈ (route h r a).val.support := by
  let D := univ.filter fun a => x ∈ (route h r a).val.support
  have hx : x ∈ D := mem_filter.mpr ⟨mem_univ _, Walk.end_mem_support _⟩
  obtain ⟨a, ha, hmax⟩ := D.exists_max_image (fun b => (route h r b).val.length) ⟨x, hx⟩
  have hxa := (mem_filter.mp ha).2
  have hn : ¬ (route h r a).val.Nil := by
    intro hn
    rw [Walk.nil_iff_support_eq.mp hn, List.mem_singleton] at hxa
    exact hne hxa
  refine ⟨a, degree_eq_one_iff_existsUnique_adj.mpr ?_, hxa⟩
  refine ⟨_, (Walk.adj_penultimate hn).symm, fun b hab => ?_⟩
  apply h.isAcyclic.eq_penultimate_of_adj_end (route h r a).property hab
  by_contra hb
  have heq : (route h r b).val = (route h r a).val.concat hab :=
    (h.existsUnique_path r b).unique (route h r b).property
      ((route h r a).property.concat hb hab)
  have hbD : b ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [heq]
    exact Walk.support_subset_support_concat _ _ hxa
  have hle := hmax b hbD
  rw [heq, Walk.length_concat] at hle
  exact Nat.not_succ_le_self _ hle

omit [Fintype V] in
private theorem route_in_support (h : K.IsTree) {S : Finset V}
    (hc : (K.induce (S : Set V)).Connected) {r v : V} (hr : r ∈ S) (hv : v ∈ S)
    {x : V} (hx : x ∈ (route h r v).val.support) : x ∈ S := by
  let i := (Embedding.induce (G := K) (S : Set V)).toHom
  obtain ⟨q, hq⟩ := hc.exists_isPath ⟨r, hr⟩ ⟨v, hv⟩
  have heq : (route h r v).val = q.map i :=
    (h.existsUnique_path r v).unique (route h r v).property
      (Walk.IsPath.map (f := i) Subtype.val_injective hq)
  rw [heq] at hx
  change x ∈ (q.map i).support at hx
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.property

omit [Fintype V] in
/-- The supported vertices along a ray all lie on the prefix ending at a single
supported vertex. The root itself is allowed as that endpoint. -/
private theorem exists_prefix_end (h : K.IsTree) {S : Finset V} {r : V} (hr : r ∈ S)
    (a : V) : ∃ b ∈ S, ∀ x ∈ S, x ∈ (route h r a).val.support →
      x ∈ (route h r b).val.support := by
  let p := (route h r a).val
  let D := S.filter fun x => x ∈ p.support
  have hrD : r ∈ D := mem_filter.mpr ⟨hr, p.start_mem_support⟩
  obtain ⟨b, hb, hmax⟩ := D.exists_max_image (fun x => (route h r x).val.length) ⟨r, hrD⟩
  obtain ⟨hbS, hbp⟩ := mem_filter.mp hb
  refine ⟨b, hbS, fun x hxS hxp => ?_⟩
  have hprefix (y : V) (hy : y ∈ p.support) : (route h r y).val = p.takeUntil y hy :=
    (h.existsUnique_path r y).unique (route h r y).property ((route h r a).property.takeUntil hy)
  have hle := hmax x (mem_filter.mpr ⟨hxS, hxp⟩)
  rw [hprefix x hxp, hprefix b hbp] at hle
  rw [hprefix b hbp]
  have hm := (p.takeUntil b hbp).getVert_mem_support (p.takeUntil x hxp).length
  rwa [Walk.getVert_takeUntil hbp hle, Walk.getVert_length_takeUntil hxp] at hm

private def leaves (K : SimpleGraph V) : Finset V :=
  univ.filter fun a => K.degree a = 1

/-- The extra root in the code also handles the one-vertex tree, which has no leaves. -/
private theorem exists_support_code (h : K.IsTree) (S : ↥(connectedSupports K)) :
    ∃ c : V × (↥(leaves K) → V), ∀ x : V, x ∈ S.val ↔
      x = c.1 ∨ ∃ a : ↥(leaves K), x ∈ (route h c.1 (c.2 a)).val.support := by
  obtain ⟨⟨r, hr⟩, hc⟩ := (mem_filter.mp S.property).2
  let f (a : ↥(leaves K)) := (exists_prefix_end h hr a.val).choose
  refine ⟨(r, f), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_cases he : x = r
    · exact Or.inl he
    obtain ⟨a, ha, hxa⟩ := exists_leaf_through h he
    exact Or.inr ⟨⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩,
      (exists_prefix_end h hr a).choose_spec.2 x hx hxa⟩
  · rintro (rfl | ⟨a, hxa⟩)
    · exact hr
    · exact route_in_support h hc hr (exists_prefix_end h hr a.val).choose_spec.1 hxa

private theorem card_connectedSupports_le (h : K.IsTree) :
    (connectedSupports K).card ≤ Fintype.card V ^ ((leaves K).card + 1) := by
  let code (S : ↥(connectedSupports K)) := (exists_support_code h S).choose
  have hinj : Function.Injective code := by
    intro S T he
    apply Subtype.ext
    ext x
    have hs := (exists_support_code h S).choose_spec x
    have ht := (exists_support_code h T).choose_spec x
    unfold code at he
    rw [hs, ht, he]
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, pow_succ,
    Nat.mul_comm] using Fintype.card_le_of_injective code hinj

end SupportCode

section Multiplicity

variable {G : SimpleGraph V}

omit [DecidableEq V] in
private theorem full_weight_eq (G : SimpleGraph V) :
    (∏ v : Core G, (pendantCount G v + 1)) = ∏ v ∈ pendantBearingCoreVerts G, (pendantCount G v + 1) := by
  symm
  apply prod_subset (subset_univ _)
  intro v _ hv
  have hzero : ¬ 0 < pendantCount G v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [Nat.eq_zero_of_not_pos hzero, zero_add]

omit [DecidableEq V] in
private theorem weight_le (G : SimpleGraph V) (S : Finset (Core G)) :
    (∏ v ∈ S, (pendantCount G v + 1)) ≤ (Fintype.card V + 1) ^ pendantAnchorCount G := by
  calc
    _ ≤ ∏ v : Core G, (pendantCount G v + 1) :=
      prod_le_prod_of_subset_of_one_le (subset_univ _) fun _ _ _ => Nat.succ_pos _
    _ = _ := full_weight_eq G
    _ ≤ ∏ _ ∈ pendantBearingCoreVerts G, (Fintype.card V + 1) :=
      prod_le_prod fun _ _ => Nat.succ_le_succ (card_le_univ _)
    _ = _ := prod_const _

omit [DecidableEq V] in
/-- The full core alone realizes at least two multiplicity choices at every anchor. -/
theorem leafStateCount_lower (hk : (coreGraph G).IsTree) :
    2 ^ pendantAnchorCount G ≤ leafStateCount G := by
  have : Nonempty (Core G) := hk.connected.nonempty
  have hu : univ ∈ connectedSupports (coreGraph G) := by
    refine mem_filter.mpr ⟨mem_univ _, univ_nonempty, ?_⟩
    rw [Finset.coe_univ]
    exact (induceUnivIso _).connected_iff.mpr hk.connected
  calc
    _ = ∏ _ ∈ pendantBearingCoreVerts G, 2 := (prod_const _).symm
    _ ≤ ∏ v ∈ pendantBearingCoreVerts G, (pendantCount G v + 1) :=
      prod_le_prod fun _ hv => Nat.succ_le_succ (mem_filter.mp hv).2
    _ = _ := (full_weight_eq G).symm
    _ ≤ leafStateCount G := single_le_sum (f := fun S => ∏ v ∈ S, (pendantCount G v + 1))
      (fun _ _ => Nat.zero_le _) hu

private theorem card_core_supports_le (ht : G.IsTree) :
    (connectedSupports (coreGraph G)).card ≤ (Fintype.card V + 1) ^ (coreLeafCount G + 1) := by
  by_cases hn : (coreVerts G).Nonempty
  · refine (card_connectedSupports_le (coreGraph_isTree ht hn)).trans (Nat.pow_le_pow_left ?_ _)
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (Nat.le_succ _)
  · have he : connectedSupports (coreGraph G) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨v, _⟩ := (mem_filter.mp hS).2.1
      exact hn ⟨v.val, v.property⟩
    rw [he, card_empty]
    exact Nat.zero_le _

/-- On a tree, root and leaf-prefix endpoints encode the support; core leaves are
anchors, so the support and multiplicity bounds are both polynomial for bounded
anchor count. This also covers an empty core, for which the state count is zero. -/
theorem leafStateCount_upper (ht : G.IsTree) :
    leafStateCount G ≤ (Fintype.card V + 1) ^ (2 * pendantAnchorCount G + 1) := by
  let n := Fintype.card V + 1
  calc
    _ ≤ (connectedSupports (coreGraph G)).card • n ^ pendantAnchorCount G :=
      sum_le_card_nsmul _ _ _ fun S _ => weight_le G S
    _ = (connectedSupports (coreGraph G)).card * n ^ pendantAnchorCount G :=
      nsmul_eq_mul _ _
    _ ≤ n ^ (coreLeafCount G + 1) * n ^ pendantAnchorCount G :=
      Nat.mul_le_mul_right _ (card_core_supports_le ht)
    _ ≤ _ := by
      rw [← pow_add]
      have := coreLeafCount_le_pendantAnchorCount G
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

end Multiplicity

end
end JoinOrder.TreeClsGraph

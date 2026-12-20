module

public import JoinOrderNext.TreeClsGraphDefs

@[expose] public section

/-!
# Tree structure and one-round cores of the obstruction families

Each non-root vertex contributes its parent edge. For the core counts we work
with the original vertices, restricting the neighbor test to the surviving ones.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical

variable {V : Type}

theorem card_spider2 (m : ℕ) : Fintype.card (Option (Fin m × Bool)) = 2 * m + 1 := by
  simp [Nat.mul_comm]

theorem card_regularComb (m : ℕ) : Fintype.card (Fin m × Fin 2) = 2 * m := by
  simp [Nat.mul_comm]

theorem card_doubleComb (m : ℕ) : Fintype.card (Fin m × Fin 3) = 3 * m := by
  simp [Nat.mul_comm]

private theorem isTree_of_parent [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (root : V) (depth : V → ℕ) (parent : V → V)
    (step : ∀ x, x ≠ root → G.Adj x (parent x) ∧ depth (parent x) < depth x)
    (cover : ∀ x y, G.Adj x y → (x ≠ root ∧ parent x = y) ∨ (y ≠ root ∧ parent y = x)) :
    G.IsTree := by
  have reach (x : V) : G.Reachable x root := by
    induction x using (measure depth).wf.induction with
    | h x ih =>
      by_cases hx : x = root
      · rw [hx]
      · exact (step x hx).1.reachable.trans (ih _ (step x hx).2)
  have hc : G.Connected :=
    { preconnected := fun x y => (reach x).trans (reach y).symm
      nonempty := ⟨root⟩ }
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have he : G.edgeFinset ⊆ (univ.erase root).image (fun x => s(x, parent x)) := by
    intro e h
    induction e using Sym2.ind with
    | _ x y =>
      rcases cover x y (mem_edgeFinset.mp h) with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact mem_image.mpr ⟨x, by simp [hx], rfl⟩
      · exact mem_image.mpr ⟨y, by simp [hy], Sym2.eq_swap⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Nat.add_le_add_right ((card_le_card he).trans card_image_le) 1
  rwa [card_erase_add_one (mem_univ _), card_univ, edgeFinset, Set.toFinset_card] at h

/-- The positivity bound is uniform across the families; the hub alone also forms a tree. -/
theorem spider2_isTree (m : ℕ) (_hm : 1 ≤ m) : (spider2 m).IsTree := by
  refine isTree_of_parent _ none
    (fun x => match x with | none => 0 | some (_, b) => if b then 2 else 1)
    (fun x => match x with | some (i, true) => some (i, false) | _ => none) ?_ ?_
  · rintro (_ | ⟨i, _ | _⟩) <;> simp [spider2]
  · rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) <;> simp [spider2, eq_comm]

private theorem comb_isTree (m k : ℕ) (hm : 1 ≤ m) : (comb m k).IsTree := by
  let root : Fin m × Fin (k + 1) := (⟨0, hm⟩, 0)
  let parent : Fin m × Fin (k + 1) → Fin m × Fin (k + 1) := fun (i, j) =>
    if j = 0 then (⟨i.val - 1, by omega⟩, 0) else (i, ⟨j.val - 1, by omega⟩)
  refine isTree_of_parent _ root (fun x => x.1.val + x.2.val) parent ?_ ?_
  · rintro ⟨i, j⟩ h
    by_cases hj : j = 0 <;> simp [root, parent, hj, comb, pathGraph_adj] at h ⊢ <;>
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_zero] at * <;> omega
  · rintro ⟨i, j⟩ ⟨a, b⟩ h
    by_cases hj : j = 0 <;> by_cases hb : b = 0 <;>
      simp [root, parent, hj, hb, comb, pathGraph_adj] at h ⊢ <;>
      simp only [Fin.ext_iff, Fin.val_zero] at * <;> omega

theorem regularComb_isTree (m : ℕ) (hm : 1 ≤ m) : (regularComb m).IsTree :=
  comb_isTree m 1 hm

theorem doubleComb_isTree (m : ℕ) (hm : 1 ≤ m) : (doubleComb m).IsTree :=
  comb_isTree m 2 hm

private theorem mem_core_of_two [Fintype V] (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z) (hne : y ≠ z) : x ∈ coreVerts G := by
  simp only [coreVerts, ite_eq_right (not_le.mpr hV), mem_filter, mem_univ, true_and]
  rw [← card_neighborFinset_eq_degree]
  apply one_lt_card.mpr
  simp only [mem_neighborFinset]
  exact ⟨y, hy, z, hz, hne⟩

private theorem not_mem_core_of_leaf [Fintype V] (G : SimpleGraph V) {x : V} (h : G.degree x = 1) :
    x ∉ coreVerts G := by
  unfold coreVerts
  split <;> simp [h]

private theorem count_core_filter [Fintype V] (G : SimpleGraph V)
    (p : Core G → Prop) [DecidablePred p] (q : V → Prop) [DecidablePred q]
    (h : ∀ v, p v ↔ q v.val) :
    (univ.filter p).card = ((coreVerts G).filter q).card := by
  apply card_bij (fun v _ => v.val)
  · exact fun v hv => mem_filter.mpr ⟨v.property, (h v).mp (mem_filter.mp hv).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro x hx
    obtain ⟨hx, hq⟩ := mem_filter.mp hx
    exact ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, (h _).mpr hq⟩, rfl⟩

private theorem count_core_leaves [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    coreLeafCount G = ((coreVerts G).filter fun x => ∃! y, y ∈ coreVerts G ∧ G.Adj x y).card := by
  unfold coreLeafCount
  apply count_core_filter G
  intro v
  rw [degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨y, hy, hu⟩
    refine ⟨y.val, ⟨y.property, hy⟩, ?_⟩
    rintro z ⟨hz, ha⟩
    exact congrArg Subtype.val (hu ⟨z, hz⟩ ha)
  · rintro ⟨y, ⟨hy, ha⟩, hu⟩
    exact ⟨⟨y, hy⟩, ha, fun z hz => Subtype.ext (hu z.val ⟨z.property, hz⟩)⟩

private theorem count_anchors [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    pendantAnchorCount G =
      ((coreVerts G).filter fun x => ∃ y, G.Adj x y ∧ G.degree y = 1).card := by
  unfold pendantAnchorCount pendantBearingCoreVerts
  apply count_core_filter G
  intro v
  simp [pendantCount, card_pos, Finset.Nonempty]

private theorem count_layer [DecidableEq V] {m : ℕ} (s : Finset V) (f : Fin m → V)
    (hf : Function.Injective f)
    (h : ∀ x, x ∈ s ↔ ∃ i, f i = x) : s.card = m := by
  have hs : s = univ.image f := by ext x; simp [h]
  rw [hs, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

section Spider

variable {m : ℕ}

private theorem spider_tip (i : Fin m) : (spider2 m).degree (some (i, true)) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨some (i, false), by simp [spider2], ?_⟩
  rintro (_ | ⟨j, _ | _⟩) <;> simp [spider2, eq_comm]

private theorem spider_middle (hm : 2 ≤ m) (i : Fin m) :
    some (i, false) ∈ coreVerts (spider2 m) := by
  apply mem_core_of_two (spider2 m) (y := none) (z := some (i, true))
  case hV => rw [card_spider2]; omega
  all_goals simp [spider2]

private theorem spider_hub (hm : 2 ≤ m) : none ∈ coreVerts (spider2 m) := by
  apply mem_core_of_two (spider2 m) (y := some (⟨0, by omega⟩, false))
    (z := some (⟨1, hm⟩, false))
  case hV => rw [card_spider2]; omega
  all_goals simp [spider2]

theorem coreLeafCount_spider2 (m : ℕ) (hm : 2 ≤ m) : coreLeafCount (spider2 m) = m := by
  rw [count_core_leaves]
  refine count_layer _ (fun i => some (i, false)) (by intro i j h; simpa using h) ?_
  rintro (_ | ⟨i, _ | _⟩) <;> simp only [mem_filter]
  · have hnot : ¬∃! y, y ∈ coreVerts (spider2 m) ∧ (spider2 m).Adj none y := by
      intro h
      have he := h.unique (y₁ := some (⟨0, by omega⟩, false)) (y₂ := some (⟨1, hm⟩, false))
        ⟨spider_middle hm _, rfl⟩ ⟨spider_middle hm _, rfl⟩
      simp at he
    simp [hnot]
  · simp only [spider_middle hm, true_and, Option.some.injEq, Prod.mk.injEq, and_true,
      exists_eq, iff_true]
    refine ⟨none, ⟨spider_hub hm, rfl⟩, ?_⟩
    rintro (_ | ⟨j, _ | _⟩) ⟨hy, ha⟩
    · rfl
    · exact (ha.2 rfl).elim
    · exact (not_mem_core_of_leaf _ (spider_tip j) hy).elim
  · simp [not_mem_core_of_leaf _ (spider_tip i)]

theorem pendantAnchorCount_spider2 (m : ℕ) (hm : 2 ≤ m) :
    pendantAnchorCount (spider2 m) = m := by
  rw [count_anchors]
  refine count_layer _ (fun i => some (i, false)) (by intro i j h; simpa using h) ?_
  rintro (_ | ⟨i, _ | _⟩) <;> simp only [mem_filter]
  · simp only [spider_hub hm, true_and, reduceCtorEq, exists_false, iff_false]
    rintro ⟨(_ | ⟨i, _ | _⟩), ha, hd⟩
    · exact ha.elim
    · exact not_mem_core_of_leaf _ hd (spider_middle hm i)
    · cases ha
  · simp only [spider_middle hm, true_and, Option.some.injEq, Prod.mk.injEq, and_true,
      exists_eq, iff_true]
    exact ⟨some (i, true), ⟨rfl, by decide⟩, spider_tip i⟩
  · simp [not_mem_core_of_leaf _ (spider_tip i)]

end Spider

section Combs

variable {m k : ℕ}

private theorem comb_adj {i a : Fin m} {j b : Fin (k + 1)} :
    (comb m k).Adj (i, j) (a, b) ↔
      (j.val = 0 ∧ b.val = 0 ∧ (i.val + 1 = a.val ∨ a.val + 1 = i.val)) ∨
      (i.val = a.val ∧ (j.val + 1 = b.val ∨ b.val + 1 = j.val)) := by
  simp only [comb, pathGraph_adj, Fin.ext_iff, Fin.val_zero]

private theorem spine_neighbor (hm : 2 ≤ m) (i : Fin m) :
    ∃ a : Fin m, i.val + 1 = a.val ∨ a.val + 1 = i.val := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, hm⟩, Or.inl (by simp [h])⟩
  · exact ⟨⟨i.val - 1, by omega⟩, Or.inr (Nat.sub_add_cancel (by omega))⟩

private theorem comb_tip (hk : 1 ≤ k) (i : Fin m) :
    (comb m k).degree (i, Fin.last k) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨(i, ⟨k - 1, by omega⟩), ?_, ?_⟩
  · exact comb_adj.mpr (.inr ⟨rfl, .inr (Nat.sub_add_cancel hk)⟩)
  · rintro ⟨a, b⟩ h
    simp only [comb_adj, Fin.val_last, Prod.mk.injEq, Fin.ext_iff] at h ⊢
    omega

private theorem mem_comb_core (hm : 2 ≤ m) (hk : 1 ≤ k) (i : Fin m) (j : Fin (k + 1)) :
    (i, j) ∈ coreVerts (comb m k) ↔ j.val < k := by
  constructor
  · intro hx
    have h : j ≠ Fin.last k := by
      rintro rfl
      exact not_mem_core_of_leaf _ (comb_tip hk i) hx
    simp only [Fin.ext_iff, ne_eq, Fin.val_last] at h
    omega
  · intro hj
    have hV : 2 < Fintype.card (Fin m × Fin (k + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact lt_of_lt_of_le (by decide : 2 < 2 * 2) (Nat.mul_le_mul hm (by omega))
    have next : (comb m k).Adj (i, j) (i, ⟨j.val + 1, by omega⟩) :=
      comb_adj.mpr (.inr ⟨rfl, .inl rfl⟩)
    by_cases h : j.val = 0
    · obtain ⟨a, ha⟩ := spine_neighbor hm i
      refine mem_core_of_two _ hV next (z := (a, 0)) (comb_adj.mpr (.inl ⟨h, rfl, ha⟩)) ?_
      simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      omega
    · refine mem_core_of_two _ hV next (z := (i, ⟨j.val - 1, by omega⟩))
        (comb_adj.mpr (.inr ⟨rfl, .inr (Nat.sub_add_cancel (by omega))⟩)) ?_
      simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega

private theorem mem_regular_core (hm : 2 ≤ m) (i : Fin m) (j : Fin 2) :
    (i, j) ∈ coreVerts (regularComb m) ↔ j = 0 := by
  rw [mem_comb_core hm (by decide : 1 ≤ 1), Fin.ext_iff, Fin.val_zero]
  omega

theorem coreSize_regularComb (m : ℕ) (hm : 2 ≤ m) : coreSize (regularComb m) = m := by
  unfold coreSize
  refine count_layer _ (fun i => (i, 0)) (fun _ _ h => congrArg Prod.fst h) ?_
  rintro ⟨i, j⟩
  simp [mem_regular_core hm, eq_comm]

theorem pendantAnchorCount_regularComb (m : ℕ) (hm : 2 ≤ m) :
    pendantAnchorCount (regularComb m) = m := by
  rw [count_anchors, filter_eq_self.mpr]
  · exact coreSize_regularComb m hm
  · rintro ⟨i, j⟩ h
    have hj := (mem_regular_core hm i j).mp h
    subst j
    exact ⟨(i, Fin.last 1), comb_adj.mpr (.inr ⟨rfl, .inl rfl⟩), comb_tip (by decide) i⟩

private theorem regular_spine_leaf (hm : 2 ≤ m) (i : Fin m) :
    (∃! y, y ∈ coreVerts (regularComb m) ∧ (regularComb m).Adj (i, 0) y) ↔
      i.val = 0 ∨ i.val + 1 = m := by
  have spine (a : Fin m) := (mem_regular_core hm a 0).mpr rfl
  constructor
  · intro h
    by_contra hn
    let a : Fin m := ⟨i.val - 1, by omega⟩
    let b : Fin m := ⟨i.val + 1, by omega⟩
    have he := h.unique (y₁ := (a, 0)) (y₂ := (b, 0))
      ⟨spine a, comb_adj.mpr (.inl ⟨rfl, rfl, .inr (Nat.sub_add_cancel (by omega))⟩)⟩
      ⟨spine b, comb_adj.mpr (.inl ⟨rfl, rfl, .inl rfl⟩)⟩
    simp only [a, b, Prod.mk.injEq, Fin.ext_iff] at he
    omega
  · intro hi
    obtain ⟨a, ha⟩ := spine_neighbor hm i
    refine ⟨(a, 0), ⟨spine a, comb_adj.mpr (.inl ⟨rfl, rfl, ha⟩)⟩, ?_⟩
    rintro ⟨b, j⟩ ⟨hb, hadj⟩
    have hj := (mem_regular_core hm b j).mp hb
    subst j
    have h := comb_adj.mp hadj
    simp only [Fin.val_zero] at h
    exact congrArg (fun x => (x, (0 : Fin 2))) (show b = a from Fin.ext (by omega))

theorem coreLeafCount_regularComb (m : ℕ) (hm : 2 ≤ m) : coreLeafCount (regularComb m) = 2 := by
  let first : Fin m := ⟨0, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  rw [count_core_leaves]
  have h : ((coreVerts (regularComb m)).filter fun x =>
      ∃! y, y ∈ coreVerts (regularComb m) ∧ (regularComb m).Adj x y) =
        {(first, 0), (last, 0)} := by
    ext ⟨i, j⟩
    by_cases hj : j = 0
    · subst j
      rw [mem_filter, regular_spine_leaf hm, mem_regular_core hm]
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, first, last, Fin.ext_iff,
        true_and, and_true]
      omega
    · simp [mem_regular_core hm, hj]
  rw [h, card_pair]
  simp only [first, last, ne_eq, Prod.mk.injEq, Fin.ext_iff, and_true]
  omega

private theorem mem_double_core (hm : 2 ≤ m) (i : Fin m) (j : Fin 3) :
    (i, j) ∈ coreVerts (doubleComb m) ↔ j.val < 2 :=
  mem_comb_core hm (by decide) i j

theorem coreLeafCount_doubleComb (m : ℕ) (hm : 2 ≤ m) : coreLeafCount (doubleComb m) = m := by
  rw [count_core_leaves]
  refine count_layer _ (fun i => (i, 1)) (fun _ _ h => congrArg Prod.fst h) ?_
  rintro ⟨i, j⟩
  rw [mem_filter, mem_double_core hm]
  simp only [Prod.mk.injEq, exists_eq_left]
  constructor
  · rintro ⟨hj, h⟩
    by_contra hn
    have hj0 : j = 0 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at hn ⊢
      omega
    subst j
    obtain ⟨a, ha⟩ := spine_neighbor hm i
    have he := h.unique (y₁ := (a, 0)) (y₂ := (i, 1))
      ⟨(mem_double_core hm a 0).mpr (by decide), comb_adj.mpr (.inl ⟨rfl, rfl, ha⟩)⟩
      ⟨(mem_double_core hm i 1).mpr (by decide), comb_adj.mpr (.inr ⟨rfl, .inl rfl⟩)⟩
    simp at he
  · rintro rfl
    refine ⟨by decide, (i, 0), ⟨(mem_double_core hm i 0).mpr (by decide),
      comb_adj.mpr (.inr ⟨rfl, .inr rfl⟩)⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hb, hadj⟩
    have h := comb_adj.mp hadj
    have hlt := (mem_double_core hm a b).mp hb
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_one, Fin.val_zero] at h ⊢
    omega

end Combs

end JoinOrder.TreeClsGraph

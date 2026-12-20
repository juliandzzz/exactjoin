import JoinOrderNext.TTNRotations

/-!
# Exact decomposition and leaf elimination for closed integer trees

First minimize the relaxation of unit charges to 1. Its tie-breaker moves
every unit join above every nonunit one. With scalar final size, all these
charges are in fact 1; the constructed component optimum is exact.
Inside a nonunit component, the fold invariant propagates from its scalar
root to every nonsingleton operand. An `IsFold` operand has no outputs
and no other nonunit boundary bond (`fold_interface`).
-/

namespace JoinOrder.TTN

namespace Op

theorem rank_closed {d : ℚ} (hd : 2 ≤ d) : (attach d 1).rank ≤ -1 / 2 := by
  rw [rank_attach (by linarith) one_ne_zero]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hd
  linarith

theorem rank_gap {a : Op} (hp : 0 < a.p) (hq : 2 ≤ a.q) : -1 / 2 < a.rank := by
  rw [rank, lt_div_iff₀ (by linarith : 0 < a.q)]
  linarith

theorem rank_block {a b : Op} (hp : 0 < a.p) (hq : 2 ≤ a.q)
    (hb : 0 < b.p) (hbq : 0 ≤ b.q) : -1 / 2 < (a.seq b).rank := by
  apply rank_gap (mul_pos hp hb)
  exact hq.trans (le_add_of_nonneg_right (mul_nonneg hp.le hbq))

theorem rank_other {q d : ℚ} (hd : 0 < d) (hq : 2 ≤ q) :
    -1 / 2 < (attach d q).rank :=
  rank_gap (div_pos (by linarith : 0 < q) hd) hq

end Op

namespace Network

open Finset JoinTree

variable {V : Type} [DecidableEq V] {G : Network V} {A B X : Finset V} {a b t : JoinTree V}

def Closed (G : Network V) (X : Finset V) : Prop := ∀ v ∈ X, G.leg v = 1

def Nonunit (G : Network V) : Prop := ∀ e ∈ G.edges, 2 ≤ G.dim e

def Positive (G : Network V) : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => Positive G l ∧ Positive G r ∧ 2 ≤ G.price l.leafSet r.leafSet

/-- At a fold, the operand with size equal to the crossing dimension
is reduced to a scalar except for the one index to be summed. -/
def LeafElimination (G : Network V) : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => LeafElimination G l ∧ LeafElimination G r ∧ G.IsFold l.leafSet r.leafSet

def RootFold (G : Network V) : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => G.IsFold l.leafSet r.leafSet

theorem Positive.exact (ht : G.Positive t) : G.relaxed t = G.work t := by
  induction t with
  | leaf => rfl
  | join a b ia ib =>
    obtain ⟨ha, hb, hp⟩ := ht
    rw [relaxed, work, ia ha, ib hb, ite_eq_right (by omega)]

theorem Min.exact (h : G.Min t) (he : G.relaxed t = G.work t) : G.Best t t.leafSet :=
  ⟨⟨h.valid, rfl⟩, fun u hu => he ▸ (h.cost u hu).trans (G.relaxed_le u)⟩

theorem Valid.positive (h : G.Valid t) (hn : G.Nonunit) : G.Positive t := by
  induction t with
  | leaf => trivial
  | join a b ia ib =>
    obtain ⟨ha, hb, _, hc⟩ := h
    obtain ⟨e, he⟩ := card_eq_one.mp hc
    refine ⟨ia ha, ib hb, ?_⟩
    rw [G.price_eq he]
    exact hn e (mem_filter.mp (show e ∈ G.cross a.leafSet b.leafSet by simp [he])).1

theorem Min.positive (h : G.Min t) (ht : ∀ l r, t = join l r → 2 ≤ G.price l.leafSet r.leafSet) :
    G.Positive t := by
  induction t with
  | leaf => trivial
  | join a b ia ib =>
    have hp := ht a b rfl
    refine ⟨ia h.left ?_, ib h.right ?_, hp⟩
    · rintro l r rfl
      have he := h.unit_up
      rw [leafSet_join] at hp
      have := G.price_pos l.leafSet r.leafSet
      omega
    · rintro l r rfl
      have he := h.swap.unit_up
      rw [G.price_comm, leafSet_join] at hp
      have := G.price_pos l.leafSet r.leafSet
      omega

theorem Min.child_fold (h : G.Min (join a b)) (hp : G.Positive (join a b))
    (hf : G.IsFold a.leafSet b.leafSet) : G.RootFold a := by
  cases a with
  | leaf => trivial
  | join x y =>
    obtain ⟨⟨_, _, hd⟩, _, hd'⟩ := hp
    rw [leafSet_join] at hd' hf
    exact h.fold_below hd' hd hf

theorem Min.fold_all (h : G.Min t) (hp : G.Positive t) (hf : G.RootFold t) :
    G.LeafElimination t := by
  induction t with
  | leaf => trivial
  | join a b ia ib =>
    obtain ⟨ha, hb, hd⟩ := hp
    change G.IsFold a.leafSet b.leafSet at hf
    refine ⟨ia h.left ha (h.child_fold ⟨ha, hb, hd⟩ hf), ib h.right hb ?_, hf⟩
    exact h.swap.child_fold ⟨hb, ha, by rwa [G.price_comm]⟩ hf.symm

theorem Min.scalar_leaves (h : G.Min t) (hp : G.Positive t) (hs : G.size t.leafSet = 1) :
    G.LeafElimination t := by
  apply h.fold_all hp
  cases t with
  | leaf => trivial
  | join a b =>
    rw [leafSet_join] at hs
    exact G.fold_scalar h.valid.2.2.1 hs

theorem Tree.scalar (ht : G.Tree X) (hc : G.Closed X) : G.size X = 1 := by
  have he : G.boundary X = ∅ := by
    ext e
    simp only [boundary, mem_filter, notMem_empty, iff_false]
    exact fun ⟨hem, h⟩ => h.elim (fun h => h.2 (ht.1 e hem).2.1) (fun h => h.2 (ht.1 e hem).1)
  simp [size, he, prod_eq_one hc]

theorem closed_leaf_optimum (ht : G.Tree X) (hc : G.Closed X) (hn : G.Nonunit) :
    ∃ t, G.Best t X ∧ G.LeafElimination t := by
  obtain ⟨t, h, rfl⟩ := exists_min ht.2
  have hp := h.valid.positive hn
  exact ⟨t, h.exact hp.exact, h.scalar_leaves hp (ht.scalar hc)⟩

theorem fold_interface (G : Network V) (hd : Disjoint A B) (hf : G.size A = G.price A B) :
    G.Closed A ∧ ∀ e ∈ G.boundary A, e ∉ G.cross A B → G.dim e = 1 := by
  have hsub : G.cross A B ⊆ G.boundary A := cross_boundary hd
  have h : (∏ v ∈ A, G.leg v) * (∏ e ∈ G.boundary A \ G.cross A B, G.dim e) = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (G.price_pos A B)
    rw [mul_assoc, one_mul, price, prod_sdiff hsub]
    exact hf
  rw [mul_eq_one, prod_eq_one_iff, prod_eq_one_iff] at h
  exact ⟨h.1, fun e he hx => h.2 e (mem_sdiff.mpr ⟨he, hx⟩)⟩

theorem fold_iff (G : Network V) (hn : G.Nonunit) (hd : Disjoint A B) :
    G.size A = G.price A B ↔ G.Closed A ∧ G.boundary A = G.cross A B := by
  constructor
  · intro h
    obtain ⟨hc, hf⟩ := G.fold_interface hd h
    refine ⟨hc, subset_antisymm ?_ (cross_boundary hd)⟩
    intro e he
    by_contra hx
    have he2 := hn e (mem_filter.mp he).1
    have he1 := hf e he hx
    omega
  · rintro ⟨hc, hb⟩
    rw [size, prod_eq_one hc, one_mul, hb, price]

def units (G : Network V) (A : Finset V) : Finset (V × V) :=
  G.edges.filter fun e => e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧ G.dim e = 1

theorem units_union (G : Network V) (hd : Disjoint A B) (hc : (G.cross A B).card = 1) :
    (G.units (A ∪ B)).card = (G.units A).card + (G.units B).card +
      if G.price A B = 1 then 1 else 0 := by
  let cut := (G.cross A B).filter fun e => G.dim e = 1
  have split : G.units (A ∪ B) = G.units A ∪ G.units B ∪ cut := by
    ext e
    have h₁ : e.1 ∈ A → e.1 ∉ B := fun ha => disjoint_left.mp hd ha
    have h₂ : e.2 ∈ A → e.2 ∉ B := fun ha => disjoint_left.mp hd ha
    simp only [units, cut, cross, mem_filter, mem_union]
    grind
  have h₁ : Disjoint (G.units A) (G.units B) := by
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd
      (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have h₂ : Disjoint (G.units A ∪ G.units B) cut := by
    apply disjoint_left.mpr
    intro e he hm
    have h₃ : e.1 ∈ A → e.1 ∉ B := fun ha => disjoint_left.mp hd ha
    have h₄ : e.2 ∈ A → e.2 ∉ B := fun ha => disjoint_left.mp hd ha
    simp only [units, cut, cross, mem_filter, mem_union] at he hm
    tauto
  rw [split, card_union_of_disjoint h₂, card_union_of_disjoint h₁]
  obtain ⟨e, he⟩ := card_eq_one.mp hc
  rw [G.price_eq he]
  by_cases hu : G.dim e = 1 <;> simp [cut, he, hu, filter_singleton]

theorem Positive.no_units (hp : G.Positive t) (hv : G.Valid t) : G.units t.leafSet = ∅ := by
  induction t with
  | leaf v =>
    ext e
    simp only [leafSet_leaf, units, mem_filter, mem_singleton, notMem_empty, iff_false]
    grind
  | join a b ia ib =>
    obtain ⟨ha, hb, hd⟩ := hp
    obtain ⟨va, vb, d, he⟩ := hv
    rw [leafSet_join, ← card_eq_zero, G.units_union d he, ia ha va, ib hb vb,
      ite_eq_right (by omega), card_empty]

/-- Cutting all and only unit bonds. Terminal supports are connected, have
no internal unit edge and have no external nonunit edge (`size = 1`). We
record the actual component optimizers, not only their objective values. -/
inductive UnitSplit (G : Network V) : Finset V → List (JoinTree V) → Prop
  | component {t : JoinTree V} (best : G.Best t t.leafSet) (scalar : G.size t.leafSet = 1)
      (nonunit : G.units t.leafSet = ∅) (leaves : G.LeafElimination t) :
      G.UnitSplit t.leafSet [t]
  | cut {A B : Finset V} {xs ys : List (JoinTree V)} (left : G.UnitSplit A xs) (right : G.UnitSplit B ys)
      (disj : Disjoint A B) (edge : (G.cross A B).card = 1) (unit : G.price A B = 1) :
      G.UnitSplit (A ∪ B) (xs ++ ys)

theorem Min.split (h : G.Min t) (hs : G.size t.leafSet = 1) :
    G.relaxed t = G.work t ∧ ∃ cs, G.UnitSplit t.leafSet cs ∧
      G.work t = (cs.map G.work).sum + (G.units t.leafSet).card := by
  have done {p : JoinTree V} (hm : G.Min p) (hpos : G.Positive p) (hsize : G.size p.leafSet = 1) :
      G.relaxed p = G.work p ∧ ∃ cs, G.UnitSplit p.leafSet cs ∧
        G.work p = (cs.map G.work).sum + (G.units p.leafSet).card := by
    have hz := hpos.no_units hm.valid
    exact ⟨hpos.exact, [p], .component (hm.exact hpos.exact) hsize hz
      (hm.scalar_leaves hpos hsize), by simp [hz]⟩
  induction t with
  | leaf => exact done h trivial hs
  | join a b ia ib =>
    by_cases hu : G.price a.leafSet b.leafSet = 1
    · rw [leafSet_join] at hs
      have hd := h.valid.2.2.1
      have hc := h.valid.2.2.2
      have hprod := G.size_mul hd
      rw [hu, hs, one_pow, one_mul, mul_eq_one] at hprod
      obtain ⟨ea, xs, xa, ha⟩ := ia h.left hprod.1
      obtain ⟨eb, ys, yb, hb⟩ := ib h.right hprod.2
      rw [leafSet_join]
      refine ⟨by simp only [relaxed, work, ea, eb, hu, hs, ite_eq_left, one_mul],
        xs ++ ys, .cut xa yb hd hc hu, ?_⟩
      rw [work, hu, hs, G.units_union hd hc, hu, List.map_append, List.sum_append, ite_eq_left rfl]
      omega
    · apply done h _ hs
      apply h.positive
      rintro x y he
      cases he
      have := G.price_pos a.leafSet b.leafSet
      omega

/-- Exact unit-bond splitting, including the cost of the scalar joins. -/
theorem unit_splitting (ht : G.Tree X) (hc : G.Closed X) :
    ∃ t cs, G.Best t X ∧ G.UnitSplit X cs ∧
      G.work t = (cs.map G.work).sum + (G.edges.filter (fun e => G.dim e = 1)).card := by
  obtain ⟨t, hm, rfl⟩ := exists_min ht.2
  obtain ⟨he, cs, hs, hw⟩ := hm.split (ht.scalar hc)
  refine ⟨t, cs, hm.exact he, hs, ?_⟩
  have hu : G.units t.leafSet = G.edges.filter (fun e => G.dim e = 1) := by
    ext e
    simp only [units, mem_filter]
    exact ⟨fun ⟨hem, _, _, _, h⟩ => ⟨hem, h⟩, fun ⟨hem, h⟩ =>
      ⟨hem, (ht.1 e hem).1, (ht.1 e hem).2.1, (ht.1 e hem).2.2, h⟩⟩
  rwa [hu] at hw

end Network
end JoinOrder.TTN

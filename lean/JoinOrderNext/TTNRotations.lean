import JoinOrderNext.TTNBasic

/-!
# Local reassociation on a single tree edge

`Min` breaks relaxed-work ties by preferring smaller nonunit supports. This one
secondary objective will move unit bonds above all nonunit bonds. The
nonunit leaf exchange itself is strict and does not rely on that tie break.
-/

namespace JoinOrder.TTN.Network

open Finset JoinTree

variable {V : Type} [DecidableEq V] {G : Network V} {a b c t : JoinTree V}

/-- Lower bound obtained by replacing every unit charge by one. Unlike actual
work, this score allows a unit edge to move up through any other edge. -/
def relaxed (G : Network V) : JoinTree V → ℕ
  | .leaf _ => 0
  | .join l r => relaxed G l + relaxed G r +
      if G.price l.leafSet r.leafSet = 1 then 1
      else G.price l.leafSet r.leafSet * G.size (l.leafSet ∪ r.leafSet)

theorem relaxed_le (G : Network V) (t : JoinTree V) : G.relaxed t ≤ G.work t := by
  induction t with
  | leaf => exact le_rfl
  | join a b ia ib =>
    rw [relaxed, work]
    apply Nat.add_le_add (Nat.add_le_add ia ib)
    split
    · exact Nat.mul_pos (G.price_pos _ _) (G.size_pos _)
    · exact le_rfl

def RelaxedBest (G : Network V) (t : JoinTree V) (X : Finset V) : Prop :=
  G.On t X ∧ ∀ u, G.On u X → G.relaxed t ≤ G.relaxed u

theorem exists_relaxed_best (G : Network V) {X : Finset V} (h : ∃ t, G.On t X) :
    ∃ t, G.RelaxedBest t X := by
  classical
  let P (n : ℕ) := ∃ t, G.On t X ∧ G.relaxed t = n
  have hp : ∃ n, P n := h.elim fun t ht => ⟨_, t, ht, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hp
  exact ⟨t, ht, fun u hu => he.le.trans (Nat.find_min' hp ⟨u, hu, rfl⟩)⟩

def span (G : Network V) : JoinTree V → ℕ
  | .leaf _ => 0
  | .join l r => span G l + span G r +
      if G.price l.leafSet r.leafSet = 1 then 0 else (l.leafSet ∪ r.leafSet).card

structure Min (G : Network V) (t : JoinTree V) : Prop where
  valid : G.Valid t
  cost : ∀ u, G.On u t.leafSet → G.relaxed t ≤ G.relaxed u
  tie : ∀ u, G.On u t.leafSet → G.relaxed u ≤ G.relaxed t → G.span t ≤ G.span u

theorem exists_min {X : Finset V} (h : ∃ t, G.On t X) :
    ∃ t, G.Min t ∧ t.leafSet = X := by
  classical
  let P (n : ℕ) := ∃ t, G.RelaxedBest t X ∧ G.span t = n
  have hp : ∃ n, P n := (G.exists_relaxed_best h).elim fun t ht => ⟨_, t, ht, rfl⟩
  obtain ⟨u, hu, he⟩ := Nat.find_spec hp
  have hx := hu.1.2
  refine ⟨u, ⟨hu.1.1, ?_, ?_⟩, hx⟩
  · rw [hx]; exact hu.2
  · rw [hx]
    intro v hv hc
    have hb : G.RelaxedBest v X := ⟨hv, fun w hw => hc.trans (hu.2 w hw)⟩
    exact he.le.trans (Nat.find_min' hp ⟨v, hb, rfl⟩)

theorem Min.best (h : G.Min t) : G.RelaxedBest t t.leafSet := ⟨⟨h.valid, rfl⟩, h.cost⟩

theorem Min.left (h : G.Min (join a b)) : G.Min a := by
  obtain ⟨ha, hb, hd, he⟩ := h.valid
  have lift (u) (hu : G.On u a.leafSet) : G.On (join u b) (join a b).leafSet := by
    simp only [On, Valid, leafSet_join, hu.2]
    exact ⟨⟨hu.1, hb, hd, he⟩, trivial⟩
  refine ⟨ha, fun u hu => ?_, fun u hu hw => ?_⟩
  · simpa only [relaxed, hu.2, Nat.add_le_add_iff_right] using h.cost _ (lift u hu)
  · have hw' : G.relaxed (join u b) ≤ G.relaxed (join a b) := by
      simpa only [relaxed, hu.2, Nat.add_le_add_iff_right] using hw
    simpa only [span, hu.2, Nat.add_le_add_iff_right] using h.tie _ (lift u hu) hw'

theorem Valid.swap (h : G.Valid (join a b)) : G.Valid (join b a) := by
  obtain ⟨ha, hb, hd, he⟩ := h
  exact ⟨hb, ha, hd.symm, by rwa [G.cross_comm]⟩

theorem relaxed_swap (G : Network V) (a b : JoinTree V) :
    G.relaxed (join a b) = G.relaxed (join b a) := by
  rw [relaxed, relaxed, G.price_comm, union_comm, Nat.add_comm (G.relaxed a)]

theorem span_swap (G : Network V) (a b : JoinTree V) :
    G.span (join a b) = G.span (join b a) := by
  rw [span, span, G.price_comm, union_comm, Nat.add_comm (G.span a)]

theorem Min.swap (h : G.Min (join a b)) : G.Min (join b a) := by
  refine ⟨h.valid.swap, ?_, ?_⟩
  · rw [G.relaxed_swap, leafSet_join, union_comm, ← leafSet_join]; exact h.cost
  · rw [G.span_swap, G.relaxed_swap, leafSet_join, union_comm, ← leafSet_join]; exact h.tie

theorem Min.right (h : G.Min (join a b)) : G.Min b := h.swap.left

theorem Min.flip (h : G.Min (join (join a b) c)) : G.Min (join (join b a) c) := by
  obtain ⟨hab, hc, hd, he⟩ := h.valid
  refine ⟨?_, ?_, ?_⟩
  · simp only [Valid, leafSet_join, union_comm b.leafSet a.leafSet]
    rw [leafSet_join] at hd he
    exact ⟨hab.swap, hc, hd, he⟩
  · have hh := h.cost
    simp only [relaxed, leafSet_join] at hh ⊢
    rwa [G.price_comm b.leafSet a.leafSet, union_comm b.leafSet a.leafSet,
      Nat.add_comm (G.relaxed b)]
  · have hh := h.tie
    simp only [relaxed, span, leafSet_join] at hh ⊢
    rwa [G.price_comm b.leafSet a.leafSet, union_comm b.leafSet a.leafSet,
      Nat.add_comm (G.relaxed b), Nat.add_comm (G.span b)]

theorem leaf_nonempty (a : JoinTree V) : a.leafSet.Nonempty := by
  induction a with
  | leaf v => simp
  | join a b ha _ => rw [leafSet_join]; exact ha.mono subset_union_left

theorem cross_boundary {A B : Finset V} (hd : Disjoint A B) :
    G.cross A B ⊆ G.boundary A := by
  intro e he
  obtain ⟨he, h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, h.imp (fun ⟨ha, hb⟩ => ⟨ha, disjoint_right.mp hd hb⟩)
    (fun ⟨ha, hb⟩ => ⟨ha, disjoint_right.mp hd hb⟩)⟩

theorem price_dvd {A B : Finset V} (G : Network V) (hd : Disjoint A B) :
    G.price A B ∣ G.size A := by
  exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ G.dim (cross_boundary (G := G) hd)) _

theorem price_le {A B : Finset V} (G : Network V) (hd : Disjoint A B) :
    G.price A B ≤ G.size A := Nat.le_of_dvd (G.size_pos A) (G.price_dvd hd)

theorem double_price {A B : Finset V} (G : Network V) (hd : Disjoint A B)
    (hne : G.size A ≠ G.price A B) : 2 * G.price A B ≤ G.size A := by
  obtain ⟨k, hk⟩ := G.price_dvd hd
  have hk2 : 2 ≤ k := by
    have hpos := G.size_pos A
    by_contra! h
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
    · simp [hk0] at hk; omega
    · simp [hk1] at hk; contradiction
  rw [hk, mul_comm]
  exact Nat.mul_le_mul_left _ hk2

/-- `a` contains the common endpoint side of the two consecutive joins. -/
structure Turn (G : Network V) (a b c : JoinTree V) : Prop where
  orig : G.Valid (join (join a b) c)
  alt : G.On (join (join a c) b) (join (join a b) c).leafSet
  first : G.price (a.leafSet ∪ b.leafSet) c.leafSet = G.price a.leafSet c.leafSet
  last : G.price (a.leafSet ∪ c.leafSet) b.leafSet = G.price a.leafSet b.leafSet

private theorem turn_of_empty (h : G.Valid (join (join a b) c))
    (he : G.cross b.leafSet c.leafSet = ∅) : G.Turn a b c := by
  obtain ⟨⟨ha, hb, hab, eab⟩, hc, hdis, hcard⟩ := h
  rw [leafSet_join, disjoint_union_left] at hdis
  have x : G.cross (a.leafSet ∪ b.leafSet) c.leafSet = G.cross a.leafSet c.leafSet := by
    rw [cross_union, he, union_empty]
  have y : G.cross (a.leafSet ∪ c.leafSet) b.leafSet = G.cross a.leafSet b.leafSet := by
    rw [cross_union, cross_comm _ c.leafSet, he, union_empty]
  have hcard' := hcard
  rw [leafSet_join, x] at hcard'
  refine ⟨⟨⟨ha, hb, hab, eab⟩, hc, by rwa [leafSet_join, disjoint_union_left], hcard⟩,
    ⟨⟨⟨ha, hc, hdis.1, hcard'⟩, hb, ?_, ?_⟩, ?_⟩, by simp only [price, x], by simp only [price, y]⟩
  · rw [leafSet_join, disjoint_union_left]
    exact ⟨hab, hdis.2.symm⟩
  · rwa [leafSet_join, y]
  · simp only [leafSet_join, union_right_comm]

theorem cross_disjoint {A B C : Finset V} (G : Network V)
    (hbc : Disjoint B C) (hab : Disjoint A B) :
    Disjoint (G.cross A C) (G.cross B C) := by
  apply disjoint_left.mpr
  intro e ha hb
  rcases (mem_filter.mp ha).2 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
    rcases (mem_filter.mp hb).2 with ⟨hb, _⟩ | ⟨hb, _⟩
  · exact disjoint_left.mp hab ha hb
  · exact disjoint_left.mp hbc hb hc
  · exact disjoint_left.mp hbc hb hc
  · exact disjoint_left.mp hab ha hb

theorem price_union {A B C : Finset V} (G : Network V)
    (hbc : Disjoint B C) (hab : Disjoint A B) :
    G.price (A ∪ B) C = G.price A C * G.price B C := by
  rw [price, cross_union, prod_union (G.cross_disjoint hbc hab)]
  rfl

theorem turns (h : G.Valid (join (join a b) c)) : G.Turn a b c ∨ G.Turn b a c := by
  have hc := h.2.2.2
  rw [leafSet_join, cross_union] at hc
  have hd := h.1.2.2.1
  have hu := h.2.2.1
  rw [leafSet_join, disjoint_union_left] at hu
  have hx := G.cross_disjoint hu.2 hd
  rw [card_union_of_disjoint hx] at hc
  by_cases hb : (G.cross b.leafSet c.leafSet).card = 0
  · exact .inl (turn_of_empty h (card_eq_zero.mp hb))
  right
  apply turn_of_empty _ (card_eq_zero.mp (by omega))
  refine ⟨h.1.swap, h.2.1, ?_, ?_⟩
  · rw [leafSet_join, disjoint_union_left]
    exact hu.symm
  · rw [leafSet_join, union_comm, ← leafSet_join]
    exact h.2.2.2

theorem Turn.output (h : G.Turn a b c) :
    G.size (a.leafSet ∪ c.leafSet) * G.size b.leafSet =
      G.price a.leafSet b.leafSet ^ 2 * G.size (a.leafSet ∪ b.leafSet ∪ c.leafSet) := by
  have hd := h.alt.1.2.2.1
  rw [leafSet_join] at hd
  rw [G.size_mul hd, h.last, union_right_comm]

/-- Unit joins cannot be immediately below a nonunit join in the selected minimum. -/
theorem Min.unit_up (h : G.Min (join (join a b) c))
    (hu : G.price a.leafSet b.leafSet = 1) :
    G.price (a.leafSet ∪ b.leafSet) c.leafSet = 1 := by
  have main {x y : JoinTree V} (hm : G.Min (join (join x y) c)) (ht : G.Turn x y c)
      (hone : G.price x.leafSet y.leafSet = 1) : G.price (x.leafSet ∪ y.leafSet) c.leafSet = 1 := by
    rw [ht.first]
    by_contra hn
    have hy := G.size_pos y.leafSet
    have out := ht.output
    rw [hone, one_pow, one_mul] at out
    have le : G.size (x.leafSet ∪ c.leafSet) ≤ G.size (x.leafSet ∪ y.leafSet ∪ c.leafSet) :=
      out ▸ Nat.le_mul_of_pos_right _ hy
    have cheap : G.relaxed (join (join x c) y) ≤ G.relaxed (join (join x y) c) := by
      simp only [relaxed, leafSet_join, ht.first, ht.last, hone, ite_eq_left, ite_eq_right hn]
      have he := Nat.mul_le_mul_left (G.price x.leafSet c.leafSet) le
      omega
    have hs := hm.tie _ ht.alt cheap
    simp only [span, leafSet_join, ht.first, ht.last, hone, ite_eq_left, ite_eq_right hn] at hs
    have hd := ht.alt.1.2.2.1
    rw [leafSet_join] at hd
    have hcard := card_union_of_disjoint hd
    rw [union_right_comm] at hcard
    have hpos := card_pos.mpr (leaf_nonempty y)
    omega
  rcases turns h.valid with ht | ht
  · exact main h ht hu
  · rw [union_comm]; exact main h.flip ht (by rwa [G.price_comm])

private theorem arithmetic {f d t z : ℕ} (hf : 2 ≤ f) (ht : 2 * t ≤ d * z) (hz : 0 < z) :
    f * t + d * z < d * (f * z) + f * z := by
  have h₁ := Nat.mul_le_mul_left f ht
  have h₂ := Nat.mul_le_mul_right (d * z) hf
  have h₃ : 0 < f * z := Nat.mul_pos (by omega) hz
  nlinarith only [h₁, h₂, h₃]

/-- Strict adjacent inversion: a complete closed leaf cannot follow a merge
of two operands that both carry another live factor. -/
private theorem turn_leaf (h : G.Min (join (join a b) c)) (ht : G.Turn a b c)
    (hf : 2 ≤ G.price (a.leafSet ∪ b.leafSet) c.leafSet)
    (hd : 2 ≤ G.price a.leafSet b.leafSet)
    (hc : G.size c.leafSet = G.price (a.leafSet ∪ b.leafSet) c.leafSet)
    (hb : G.size b.leafSet ≠ G.price a.leafSet b.leafSet) : False := by
  have hp := G.double_price ht.orig.1.2.2.1.symm (by rwa [G.price_comm])
  rw [G.price_comm b.leafSet] at hp
  have hdiv := Nat.mul_le_mul_left (G.size (a.leafSet ∪ c.leafSet)) hp
  rw [ht.output, sq, mul_assoc, mul_left_comm, mul_comm (G.size _), ← mul_assoc,
    mul_comm (2 : ℕ), mul_assoc] at hdiv
  have ha := G.price_pos a.leafSet b.leafSet
  have bound := Nat.le_of_mul_le_mul_left hdiv ha
  have hdis := h.valid.2.2.1
  rw [leafSet_join] at hdis
  have hprod := G.size_mul hdis
  rw [hc, sq, mul_assoc, mul_comm (G.size _)] at hprod
  have hold := Nat.eq_of_mul_eq_mul_left (G.price_pos _ _) hprod
  have cheap := arithmetic hf bound (G.size_pos _)
  have hcmp := h.cost _ ht.alt

  simp only [relaxed, leafSet_join, ht.last, ← ht.first, hold, ite_eq_right (show
    G.price (a.leafSet ∪ b.leafSet) c.leafSet ≠ 1 by omega),
    ite_eq_right (show G.price a.leafSet b.leafSet ≠ 1 by omega),
    union_right_comm a.leafSet c.leafSet b.leafSet] at hcmp
  omega

def IsFold (G : Network V) (A B : Finset V) : Prop :=
  G.size A = G.price A B ∨ G.size B = G.price A B

theorem IsFold.symm {A B : Finset V} (h : G.IsFold A B) : G.IsFold B A := by
  rw [IsFold, G.price_comm]
  exact Or.symm h

/-- When the result of a join is itself a complete closed leaf, at least
one of the two operands was already a complete closed leaf. -/
private theorem turn_complete (ht : G.Turn a b c)
    (hs : G.size (a.leafSet ∪ b.leafSet) = G.price (a.leafSet ∪ b.leafSet) c.leafSet) :
    G.size b.leafSet = G.price a.leafSet b.leafSet := by
  have hd := ht.orig.2.2.1
  rw [leafSet_join, disjoint_union_left] at hd
  have hab := ht.orig.1.2.2.1
  have hdiv := G.price_le (disjoint_union_left.mpr ⟨hab.symm, hd.1.symm⟩).symm
  rw [G.price_comm, G.price_union hd.1.symm hd.2, G.price_comm b.leafSet,
    G.price_comm c.leafSet, ← ht.first] at hdiv
  have hy := Nat.mul_le_mul_right (G.size b.leafSet) hdiv
  rw [G.size_mul hab, hs, sq, mul_assoc, mul_assoc,
    mul_comm (G.price a.leafSet b.leafSet) (G.price (_ ∪ _) _)] at hy
  have le := Nat.le_of_mul_le_mul_left hy (G.price_pos _ _)
  refine le_antisymm ?_ (by rw [G.price_comm]; exact G.price_le hab.symm)
  exact Nat.le_of_mul_le_mul_left le (G.price_pos _ _)

/-- A fold at the top forces a fold at each nonsingleton child. -/
theorem Min.fold_below (h : G.Min (join (join a b) c))
    (hf : 2 ≤ G.price (a.leafSet ∪ b.leafSet) c.leafSet)
    (hd : 2 ≤ G.price a.leafSet b.leafSet)
    (hc : G.IsFold (a.leafSet ∪ b.leafSet) c.leafSet) : G.IsFold a.leafSet b.leafSet := by
  have main {x y : JoinTree V} (hm : G.Min (join (join x y) c)) (ht : G.Turn x y c)
      (hf' : 2 ≤ G.price (x.leafSet ∪ y.leafSet) c.leafSet)
      (hd' : 2 ≤ G.price x.leafSet y.leafSet)
      (hc' : G.IsFold (x.leafSet ∪ y.leafSet) c.leafSet) : G.IsFold x.leafSet y.leafSet := by
    right
    rcases hc' with hs | hs
    · exact turn_complete ht hs
    · exact Classical.byContradiction (turn_leaf hm ht hf' hd' hs)
  rcases turns h.valid with ht | ht
  · exact main h ht hf hd hc
  · exact (main h.flip ht (by rwa [union_comm]) (by rwa [G.price_comm])
      (by rwa [union_comm])).symm

theorem fold_scalar {A B : Finset V} (G : Network V) (hd : Disjoint A B)
    (hs : G.size (A ∪ B) = 1) : G.IsFold A B := by
  left
  have hle : G.price A B ≤ G.size B := by rw [G.price_comm]; exact G.price_le hd.symm
  have hy := Nat.mul_le_mul_left (G.size A) hle
  rw [G.size_mul hd, hs, mul_one, sq] at hy
  exact le_antisymm (Nat.le_of_mul_le_mul_right hy (G.price_pos _ _)) (G.price_le hd)

end JoinOrder.TTN.Network

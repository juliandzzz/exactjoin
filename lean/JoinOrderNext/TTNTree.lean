import JoinOrderNext.TTNBasic
import JoinOrder.XPComplete

/-!
# The recursive TTN tree certificate and the undirected graph

In a duplicate-free plan without outer products every join consumes at least
one stored bond. Equality of the bond count with the number of joins forces
every cut to be unique. For a full plan, connectedness then forces forgetting
the stored orientations to preserve that count, excluding opposite copies.
-/

namespace JoinOrder.TTN.Network

open Finset JoinTree QueryGraph SimpleGraph

variable {V : Type} [DecidableEq V] {G : Network V}

/-- The internal bonds split into the two child inventories and the root cut. -/
private theorem internal_split {A B : Finset V} (hd : Disjoint A B) :
    (G.cross (A ∪ B) (A ∪ B)).card =
      (G.cross A A).card + (G.cross B B).card + (G.cross A B).card := by
  simp only [cross, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h₁ : e.1 ∈ A → e.1 ∉ B := fun ha => disjoint_left.mp hd ha
  have h₂ : e.2 ∈ A → e.2 ∉ B := fun ha => disjoint_left.mp hd ha
  by_cases ha : e.1 ∈ A <;> by_cases hb : e.1 ∈ B <;>
    by_cases hc : e.2 ∈ A <;> by_cases he : e.2 ∈ B <;> simp_all

variable [Fintype V] {t : JoinTree V}

/-- Use the join model's adjacency and plan predicates. Its cardinalities here
are tensor sizes, not a replacement for the bond-dependent work objective. -/
def supportProblem (G : Network V) : Problem V where
  Adj a b := (a, b) ∈ G.edges
  card X := G.size X

instance supportDecidable (G : Network V) : DecidableRel G.supportProblem.Adj :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ G.edges))

/-- The simple undirected graph obtained by dropping loops and forgetting orientations. -/
abbrev graph (G : Network V) : SimpleGraph V := queryGraph G.supportProblem

theorem graph_adj {a b : V} : G.graph.Adj a b ↔
    a ≠ b ∧ ((a, b) ∈ G.edges ∨ (b, a) ∈ G.edges) := Iff.rfl

private theorem cross_nonempty {A B : Finset V} :
    (G.cross A B).Nonempty ↔ HasCrossingEdge G.supportProblem A B := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨he, h⟩ := mem_filter.mp he
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨_, ha, _, hb, Or.inl he⟩
    · exact ⟨_, ha, _, hb, Or.inr he⟩
  · rintro ⟨a, ha, b, hb, hab | hba⟩
    · exact ⟨(a, b), mem_filter.mpr ⟨hab, Or.inl ⟨ha, hb⟩⟩⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨hba, Or.inr ⟨ha, hb⟩⟩⟩

theorem Valid.on_support (ht : G.Valid t) : JoinOrder.On G.supportProblem t.leafSet t := by
  induction t with
  | leaf v => exact ⟨rfl, by simp, trivial⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, he⟩ := ht
    have h := cross_nonempty.mp (card_pos.mp (he.symm ▸ Nat.zero_lt_one))
    exact glue ⟨(leafSet_join _ _).symm, hd, h, ⟨l, ihl hl⟩, ⟨r, ihr hr⟩⟩ (ihl hl) (ihr hr)

private theorem count_joins (h₀ : ∀ e ∈ G.edges, e.1 ≠ e.2)
    (ht : JoinOrder.On G.supportProblem t.leafSet t) :
    t.leafSet.card ≤ (G.cross t.leafSet t.leafSet).card + 1 ∧
    (G.Valid t ↔ (G.cross t.leafSet t.leafSet).card + 1 = t.leafSet.card) := by
  induction t with
  | leaf v =>
    have hempty : G.cross {v} {v} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      simp only [cross, mem_filter, mem_singleton] at he
      exact h₀ e he.1 (by rcases he.2 with h | h <;> simp [h.1, h.2])
    simp [Valid, hempty]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, _, hd, hc, _⟩ := joinChildren ht
    obtain ⟨hlb, hlv⟩ := ihl hl
    obtain ⟨hrb, hrv⟩ := ihr hr
    have hp := card_pos.mpr (cross_nonempty.mpr hc)
    rw [leafSet_join, card_union_of_disjoint hd, internal_split hd, Valid, hlv, hrv,
      and_iff_right hd]
    omega

/-- For loopless data, a full no-outer-product plan has unique cuts exactly when
the stored bond count is the tree count. -/
theorem on_univ_iff (h₀ : ∀ e ∈ G.edges, e.1 ≠ e.2) :
    G.On t univ ↔ IsValidPlan G.supportProblem t ∧ G.edges.card + 1 = Fintype.card V := by
  have hall : G.cross univ univ = G.edges := by simp [cross]
  constructor
  · rintro ⟨hv, hs⟩
    have hp := hv.on_support
    refine ⟨⟨⟨hp.2.1, hs⟩, hp.2.2⟩, ?_⟩
    simpa only [hs, hall, card_univ] using (count_joins h₀ hp).2.mp hv
  · rintro ⟨⟨⟨hn, hs⟩, hc⟩, he⟩
    refine ⟨(count_joins h₀ ⟨rfl, hn, hc⟩).2.mpr ?_, hs⟩
    rwa [hs, hall, card_univ]

theorem tree_iff_connected_card : G.Tree univ ↔
    (∀ e ∈ G.edges, e.1 ≠ e.2) ∧ G.graph.Connected ∧ G.edges.card + 1 = Fintype.card V := by
  constructor
  · rintro ⟨h, t, ht⟩
    have h₀ := fun e he => (h e he).2.2
    obtain ⟨hp, he⟩ := (on_univ_iff h₀).mp ht
    have hc := connected_support hp.1.1 hp.2
    rw [hp.1.2, coe_univ] at hc
    exact ⟨h₀, (induceUnivIso _).connected_iff.mp hc, he⟩
  · rintro ⟨h₀, hc, he⟩
    obtain ⟨t, ht⟩ := XPComplete.exists_valid (p := G.supportProblem) hc
    exact ⟨fun e h => ⟨mem_univ _, mem_univ _, h₀ e h⟩, t, (on_univ_iff h₀).mpr ⟨ht, he⟩⟩

/-- On a certified tree, the TTN and ordinary no-cross-product plan spaces agree. -/
theorem Tree.on_iff_isValidPlan (ht : G.Tree univ) (t : JoinTree V) :
    G.On t univ ↔ IsValidPlan G.supportProblem t := by
  obtain ⟨h₀, _, he⟩ := tree_iff_connected_card.mp ht
  rw [on_univ_iff h₀, and_iff_left he]

private def forgetOrientation (e : V × V) : Sym2 V := s(e.1, e.2)

private theorem graph_card (h₀ : ∀ e ∈ G.edges, e.1 ≠ e.2) :
    Nat.card G.graph.edgeSet = (G.edges.image forgetOrientation).card := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, graph_adj, mem_image]
    constructor
    · rintro ⟨_, hab | hba⟩
      · exact ⟨(a, b), hab, rfl⟩
      · exact ⟨(b, a), hba, Sym2.eq_swap⟩
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      change s(x, y) = s(a, b) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h₀ _ hxy, Or.inl hxy⟩
      · exact ⟨(h₀ _ hxy).symm, Or.inr hxy⟩

private theorem no_swap_iff_card (h₀ : ∀ e ∈ G.edges, e.1 ≠ e.2) :
    (∀ e ∈ G.edges, e.swap ∉ G.edges) ↔ Nat.card G.graph.edgeSet = G.edges.card := by
  rw [graph_card h₀, card_image_iff]
  constructor
  · rintro ho ⟨a, b⟩ hab ⟨x, y⟩ hxy h
    change s(a, b) = s(x, y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (ho _ hab hxy).elim
  · intro hi e he hs
    have h : e = e.swap := hi he hs Sym2.eq_swap
    exact h₀ e he (congrArg Prod.fst h)

/-- The recursive certificate characterizes a simple tree stored once per edge.
The no-swap condition also excludes loops, since a loop is its own reverse. -/
theorem tree_iff_oriented_isTree : G.Tree univ ↔
    (∀ e ∈ G.edges, e.swap ∉ G.edges) ∧ G.graph.IsTree := by
  rw [tree_iff_connected_card, isTree_iff_connected_and_card]
  have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  constructor
  · rintro ⟨h₀, hc, he⟩
    have h₁ := hc.card_vert_le_card_edgeSet_add_one
    have h₂ := (graph_card h₀).trans_le card_image_le
    exact ⟨(no_swap_iff_card h₀).mpr (by omega), hc, by omega⟩
  · rintro ⟨ho, hc, he⟩
    have h₀ : ∀ e ∈ G.edges, e.1 ≠ e.2 := by
      rintro ⟨a, b⟩ hab (rfl : a = b)
      exact ho _ hab hab
    rw [(no_swap_iff_card h₀).mp ho, hv] at he
    exact ⟨h₀, hc, he⟩

theorem Tree.oriented (ht : G.Tree univ) {a b : V} (he : (a, b) ∈ G.edges) :
    (b, a) ∉ G.edges := (tree_iff_oriented_isTree.mp ht).1 _ he

theorem tree_iff_isTree (ho : ∀ e ∈ G.edges, e.swap ∉ G.edges) :
    G.Tree univ ↔ G.graph.IsTree := by
  rw [tree_iff_oriented_isTree, and_iff_right ho]

end JoinOrder.TTN.Network

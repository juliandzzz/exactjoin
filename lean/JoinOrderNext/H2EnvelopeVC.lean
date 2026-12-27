module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A two-change obstruction and a quadratic bound on binary families

`Turn u v` says the unequal bits start with `1:0` and end with `0:1`, either run
possibly empty. If each pair admits one orientation, in particular no three
coordinates can realize both `101` and `010`. We use the head/tail proof of
the dimension-two Sauer bound directly, writing it as `2|S| ≤ n(n+1)+2`. -/

namespace JoinOrder.H2.Envelope
open Finset

/-- Coordinatewise order, with equal lengths. -/
def Below : List Bool → List Bool → Prop
  | [], [] => True
  | a :: u, b :: v => a ≤ b ∧ Below u v
  | _, _ => False

/-- After a strict `0:1` the remainder is coordinatewise ordered. -/
def Turn : List Bool → List Bool → Prop
  | [], [] => True
  | a :: u, b :: v => Turn u v ∧ (a < b → Below u v)
  | _, _ => False

variable {u v : List Bool}

theorem Below.turn (h : Below u v) : Turn u v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Below, Turn]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v => exact ⟨ih h.2, fun _ => h.2⟩

theorem Below.reverseTurn (h : Below u v) : Turn v u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Below, Turn]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v => exact ⟨ih h.2, fun hlt => False.elim ((not_lt_of_ge h.1) hlt)⟩

private theorem comparable (h : Turn u v) (g : Turn v u) : Below u v ∨ Below v u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Below, Turn]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact .inl ⟨hab.le, h.2 hab⟩
      · exact (ih h.1 g.1).imp (fun h => ⟨le_rfl, h⟩) (fun h => ⟨le_rfl, h⟩)
      · exact .inr ⟨hba.le, g.2 hba⟩

private theorem countMono (h : Below u v) :
    u.count true ≤ v.count true ∧ (u.count true = v.count true → u = v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Below]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      have ⟨hle, heq⟩ := ih h.2
      have hab := h.1
      cases a <;> cases b
      · simpa [List.count_cons] using And.intro hle heq
      · simp; omega
      · exact False.elim ((by decide : ¬ true ≤ false) hab)
      · simpa [List.count_cons] using And.intro hle heq

private def fiber (s : Finset (List Bool)) (b : Bool) : Finset (List Bool) :=
  s.image List.tail |>.filter fun u => b :: u ∈ s

private theorem memFiber {s : Finset (List Bool)} {b : Bool} : u ∈ fiber s b ↔ b :: u ∈ s := by
  simp only [fiber, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨_, h, rfl⟩, h⟩⟩

private theorem duplicated {s : Finset (List Bool)} {n : ℕ}
    (len : ∀ u ∈ s, u.length = n + 1)
    (turn : ∀ u ∈ s, ∀ v ∈ s, Turn u v ∨ Turn v u) :
    (fiber s false ∩ fiber s true).card ≤ n + 1 := by
  rw [← card_range (n + 1)]
  apply card_le_card_of_injOn (fun u => u.count true)
  · intro u hu
    have h := len _ (memFiber.mp (mem_inter.mp hu).1)
    simp only [List.length_cons, Nat.succ.injEq] at h
    exact mem_range.mpr (Nat.lt_succ_of_le (h ▸ List.count_le_length))
  · intro u hu v hv eq
    obtain ⟨u0, u1⟩ := mem_inter.mp hu
    obtain ⟨v0, v1⟩ := mem_inter.mp hv
    have chain : Below u v ∨ Below v u := by
      rcases turn _ (memFiber.mp u0) _ (memFiber.mp v1) with h | h
      · exact .inl (h.2 (by decide))
      rcases turn _ (memFiber.mp v0) _ (memFiber.mp u1) with g | g
      · exact .inr (g.2 (by decide))
      exact comparable g.1 h.1
    exact chain.elim (fun h => (countMono h).2 eq) (fun h => ((countMono h).2 eq.symm).symm)

/-- A family with a single switch in the unequal bits has quadratic size. -/
theorem card_of_turn (s : Finset (List Bool)) (n : ℕ)
    (len : ∀ u ∈ s, u.length = n)
    (turn : ∀ u ∈ s, ∀ v ∈ s, Turn u v ∨ Turn v u) : 2 * s.card ≤ n * (n + 1) + 2 := by
  induction n generalizing s with
  | zero =>
    suffices s.card ≤ 1 by omega
    rw [card_le_one]
    exact fun u hu v hv => (List.length_eq_zero_iff.mp (len u hu)).trans
      (List.length_eq_zero_iff.mp (len v hv)).symm
  | succ n ih =>
    have lc : ∀ b u, u ∈ fiber s b → u.length = n := by
      intro b u h
      simpa using len _ (memFiber.mp h)
    have lift : ∀ u ∈ fiber s false ∪ fiber s true, ∃ b, u ∈ fiber s b := by
      intro u hu
      exact (mem_union.mp hu).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    have bound := ih (fiber s false ∪ fiber s true) (by
      intro u hu
      obtain ⟨b, hb⟩ := lift u hu
      exact lc b u hb) (by
      intro u hu v hv
      obtain ⟨a, ha⟩ := lift u hu
      obtain ⟨b, hb⟩ := lift v hv
      exact (turn _ (memFiber.mp ha) _ (memFiber.mp hb)).imp And.left And.left)
    have hs : s ⊆ (fiber s false).image (List.cons false) ∪
        (fiber s true).image (List.cons true) := by
      intro u hu
      cases u with
      | nil => have := len [] hu; simp at this
      | cons b u =>
        cases b
        · exact mem_union.mpr (.inl (mem_image.mpr ⟨u, memFiber.mpr hu, rfl⟩))
        · exact mem_union.mpr (.inr (mem_image.mpr ⟨u, memFiber.mpr hu, rfl⟩))
    have hsum : s.card ≤ (fiber s false).card + (fiber s true).card :=
      (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
    rw [← card_union_add_card_inter] at hsum
    have hdup := duplicated len turn
    nlinarith

end JoinOrder.H2.Envelope

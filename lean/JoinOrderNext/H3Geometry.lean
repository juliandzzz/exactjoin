import JoinOrderNext.H3Graph

/-! # Closed supports and the three forced seed cherries -/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

private def onArm (a : Arm) : V n → Prop
  | .hub => False
  | .seed b | .term b => a = b
  | .anchor j | .u j | .v j => a = j.2

/-- The delivery edge is the only edge crossing the cut around an arm. -/
private theorem confined {S : Support n} (h : Coherent S) (a : Arm) (ha : V.seed a ∈ S)
    (cut : ¬Active (.del a) S) : ∀ y ∈ S, onArm a y := by
  intro y hy
  refine h (onArm a) ?_ _ ha y hy rfl
  intro e he
  cases e with
  | anchor j =>
    simp only [E.left, E.right, prev]
    split <;> rfl
  | del b =>
    change False ↔ a = b
    exact iff_of_false id (fun hab => cut (hab.symm ▸ he))
  | term | u | v => rfl

theorem shape (S : Support n) (hc : Closed S) (h : Coherent S) : Shape S := by
  refine ⟨hc, ?_, ?_⟩
  · intro hh a ha
    by_contra ht
    exact confined h a ha (fun e => ht e.2) .hub hh
  · intro hh a b ha hb
    exact confined h a ha (fun e => hh e.1) (.seed b) hb

theorem anchor_prefix {S : Support n} (hc : Closed S) (j : J n) (hj : V.anchor j ∈ S) :
    V.seed j.2 ∈ S ∧ ∀ i : Fin n, i ≤ j.1 → V.anchor (i, j.2) ∈ S := by
  rcases j with ⟨⟨k, hk⟩, a⟩
  induction k with
  | zero =>
    refine ⟨hc.anchor _ hj, fun i hi => ?_⟩
    have : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst i
    exact hj
  | succ k ih =>
    obtain ⟨ha, hp⟩ := ih (by omega) (hc.anchor _ hj)
    refine ⟨ha, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | lt
    · exact hj
    · exact hp i (Nat.le_of_lt_succ lt)

private def armOf : E n → Arm
  | .anchor j | .u j | .v j => j.2
  | .term a | .del a => a

/-- The right endpoint forces the seed edge of its own arm. -/
private theorem seeded {s : Sites n} (hs : Layout s) (h : ∀ e, Shape (s e)) (e : E n) :
    Active (.anchor (0, armOf e)) (s e) := by
  have ha : V.seed (armOf e) ∈ s e := by
    have hr := (hs.self e).2
    have hc := (h e).toClosed
    cases e with
    | anchor j => exact (anchor_prefix hc j hr).1
    | term a | del a => exact (anchor_prefix hc (last a) (hc.term a hr)).1
    | u j => exact (anchor_prefix hc j (hc.u j hr)).1
    | v j => exact (anchor_prefix hc j (hc.u j (hc.v j hr))).1
  exact ⟨ha, (h e).seed _ ha⟩

private theorem seed_size {s : Sites n} (hs : Layout s) (h : ∀ e, Shape (s e)) (a : Arm) :
    (s (.anchor (0, a))).card = 2 := by
  let e : E n := .anchor (0, a)
  have ha : V.seed a ∈ s e := (hs.self e).1
  have hc := h e
  have nh : V.hub ∉ s e := by
    intro hh
    have he := hs.sep (.del a) e ⟨hh, hc.full hh a ha⟩ (seeded hs h (.del a))
    contradiction
  -- Every active edge lies on this arm, so its own site contains e as well.
  have right (f : E n) (hf : Active f (s e)) : f.right = V.anchor (0, a) := by
    have hf' := seeded hs h f
    have hfa := hc.one nh (armOf f) a (hs.down f e hf hf'.1) ha
    rw [hfa] at hf'
    exact congrArg E.right (hs.sep f e hf hf')
  have pair : s e = {V.seed a, V.anchor (0, a)} := by
    refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr (hs.self e).2))
    intro x hx
    rw [mem_insert, mem_singleton]
    cases x with
    | hub => exact (nh hx).elim
    | seed b => exact Or.inl (congrArg V.seed (hc.one nh b a hx ha))
    | anchor j => exact Or.inr (right (.anchor j) ⟨hc.anchor j hx, hx⟩)
    | term b => exact Or.inr (right (.term b) ⟨hc.term b hx, hx⟩)
    | u j => exact Or.inr (right (.u j) ⟨hc.u j hx, hx⟩)
    | v j => exact Or.inr (right (.v j) ⟨hc.v j hx, hx⟩)
  rw [pair, card_pair_eq_two_iff]
  exact fun h => nomatch h

theorem cherry_count (s : Sites n) (hs : Layout s) (h : ∀ e, Shape (s e)) :
    (univ.filter fun e => (s e).card = 2).card = 3 := by
  trans (univ : Finset Arm).card
  · symm
    apply card_bij (fun a _ => E.anchor (0, a))
    · exact fun a _ => mem_filter.mpr ⟨mem_univ _, seed_size hs h a⟩
    · intro a _ b _ hab
      simpa using hab
    · intro e he
      have hf := seeded hs h e
      have eq := eq_of_subset_of_card_le (hs.down _ _ hf) (by
        rw [(mem_filter.mp he).2, seed_size hs h])
      refine ⟨armOf e, mem_univ _, hs.sep _ _ hf ?_⟩
      rw [eq]
      exact hs.self e
  · simp [Arm]

end
end JoinOrder.H3

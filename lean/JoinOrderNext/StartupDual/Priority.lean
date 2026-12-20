import JoinOrderNext.StartupDual.Agenda

/-! # Numerical form of the startup key

A vector enumerates exactly the missing number of edges. `Finset.inf` takes
the true minimum, returning +∞ if no such matching exists. On all queued
labels the matching is outside the paid support. Class zero is never queued:
it is a free singleton seed which can itself become part of the first cherry. -/

namespace JoinOrder.StartupDual

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {k i : ℕ} {S : Finset V} {x B : ℚ}

noncomputable def minRawMatching (p : Problem V) (k : ℕ) (S : Finset V) (i : ℕ) : WithTop ℚ :=
  (univ.filter fun e : List.Vector (Finset V) (k - i) => Completion p k S i e.toList).inf
    fun e => ↑(e.toList.map p.card).sum

noncomputable def agendaKey (p : Problem V) (k : ℕ) (S : Finset V) (i : ℕ) (x : ℚ) : WithTop ℚ :=
  ↑x + minRawMatching p k S i

private theorem shift (z : WithTop ℚ) (a b : ℚ) : z + ↑a < ↑b ↔ z < ↑(b - a) := by
  cases z using WithTop.recTopCoe with
  | top => simp
  | coe z => rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, lt_sub_iff_add_lt]

theorem agendaKey_lt : agendaKey p k S i x < ↑B ↔ KeyBelow p k S i x B := by
  rw [agendaKey, add_comm, shift, minRawMatching, Finset.inf_lt_iff]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.toList, (mem_filter.mp he).2, by
      rw [WithTop.coe_lt_coe, lt_sub_iff_add_lt] at h
      rwa [add_comm]⟩
  · rintro ⟨es, he, h⟩
    exact ⟨⟨es, he.size⟩, mem_filter.mpr ⟨mem_univ _, he⟩,
      WithTop.coe_lt_coe.mpr (lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact h))⟩

private theorem le_of_cuts {a b : WithTop ℚ} (h : ∀ B : ℚ, b < ↑B → a < ↑B) : a ≤ b := by
  by_contra! hlt
  cases a using WithTop.recTopCoe with
  | coe a => exact lt_irrefl _ (h a hlt)
  | top =>
    cases b using WithTop.recTopCoe with
    | top => exact lt_irrefl _ hlt
    | coe b => exact WithTop.not_top_lt _ (h (b + 1) (WithTop.coe_lt_coe.mpr (by linarith)))

/-- The non-strict monotonicity includes infeasible keys and creation of a
cherry. For a non-cherry join `startup_key_mono` also saves its root charge. -/
theorem agendaKey_mono (hcard : ∀ X, 0 ≤ p.card X) {l r : JoinTree V}
    (ht : On p S (.join l r)) (k : ℕ) :
    let F (t : JoinTree V) := agendaKey p k t.leafSet (hSat t) (COut p t)
    max (F l) (F r) ≤ F (.join l r) := by
  intro F
  apply le_of_cuts
  intro B hB
  unfold F at hB ⊢
  rw [ht.1, agendaKey_lt] at hB
  rw [max_lt_iff, agendaKey_lt, agendaKey_lt]
  obtain ⟨⟨es, he, hel⟩, ⟨fs, hf, hfr⟩⟩ := startup_key_mono hcard ht hB
  have hle : B - (if 3 ≤ S.card then p.card S else 0) ≤ B := by
    apply sub_le_self
    split <;> simp [hcard]
  exact ⟨⟨es, he, hel.trans_le hle⟩, ⟨fs, hf, hfr.trans_le hle⟩⟩

end JoinOrder.StartupDual

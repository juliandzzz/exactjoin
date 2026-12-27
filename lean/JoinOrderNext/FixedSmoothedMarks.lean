import JoinOrderNext.FixedSmoothedRange

/-! Charge each early join to one marked vertex. Equal-size join occurrences
cannot share a vertex in a valid plan, so the charge is injective at each depth. -/

namespace JoinOrder.FixedSmoothedRange

open ExcessPrefix Finset

variable {V : Type*} [DecidableEq V] {t : JoinTree V}

private theorem internal_subset {S : Finset V} (hs : S ∈ internalSupports t) :
    S ⊆ t.leafSet := by
  induction t with
  | leaf a => simp [internalSupports] at hs
  | join l r ihl ihr =>
    rw [JoinTree.leafSet_join]
    simp only [internalSupports, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact (ihl hs).trans subset_union_left
    · exact (ihr hs).trans subset_union_right
    · exact Subset.rfl

variable [Fintype V] {p : Problem V}

private theorem level_disjoint {T : Finset V} (ht : On p T t) :
    (internalSupports t).Pairwise (fun A B => A.card = B.card → Disjoint A B) := by
  induction t generalizing T with
  | leaf a => simp [internalSupports]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    rw [internalSupports, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨ihl hl, ihr hr, ?_⟩, by simp, ?_⟩
    · intro A hA B hB _
      exact hc.2.1.mono (internal_subset hA) (internal_subset hB)
    · intro A hA B hB heq
      rw [List.mem_singleton.mp hB, hc.1] at heq
      obtain ⟨hs, hposl, hposr⟩ := legalCard hc
      rcases List.mem_append.mp hA with ha | ha <;>
        have hle := card_le_card (internal_subset ha) <;> omega

/-- A common set of `m + 1` marks suffices even if a mark is reused at
different depths. Indices count occurrences, not distinct support values. -/
theorem yes_of_marks {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
    {w : Coeff V ℤ} {R m : ℕ} {t : JoinTree V} (ht : IsValidPlan p t)
    (M : Finset V) (hm : M.card ≤ m + 1)
    (early : ∀ S ∈ internalSupports t, -(R : ℤ) < 8 * total p w S →
      total p w S = 1 - (S.card : ℤ) ∧ ∃ x ∈ S, x ∈ M) : YesShape p w R m t := by
  refine ⟨fun S hS he => (early S hS he).1, ?_⟩
  intro k _
  let I := earlyIndices p w R t k
  have marked (i : I) : ∃ x : M, x.val ∈ support t i.val := by
    obtain ⟨x, hx, hxM⟩ := (early _ (List.get_mem _ i.val) (mem_filter.mp i.property).2.1).2
    exact ⟨⟨x, hxM⟩, hx⟩
  choose mark hmark using marked
  have size (i : I) : (support t i.val).card = k + 1 := (mem_filter.mp i.property).2.2
  have separate (i j : I) (hij : i.val < j.val) : mark i ≠ mark j := by
    have hd := List.pairwise_iff_get.mp (level_disjoint (on_univ_iff_valid.mpr ht))
      i.val j.val hij ((size i).trans (size j).symm)
    intro heq
    exact disjoint_left.mp hd (hmark i) (heq.symm ▸ hmark j)
  refine le_trans (card_le_card_of_injective (f := mark) ?_) hm
  intro i j h
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt fun hlt => separate j i hlt h.symm)
    (le_of_not_gt fun hlt => separate i j hlt h)

end JoinOrder.FixedSmoothedRange

import JoinOrderNext.H2OffersPrefix

/-! # Physical offers on an indexed arm

Deleting the gate leaves the high suffix high, since all free arm jobs have
nonnegative rank. The ungated insertion constant can therefore be used on
the very same low prefix as the physical gate cut. Ties in total charge are
resolved by the realized last-job schedule.
-/

namespace JoinOrder.H2.Cutoff

open Spine
noncomputable section
variable {A : Type*} {P S D : List (Step A)}

/-- Appending the released job at the end is always a feasible competitor.
On a tie we can take this schedule even if `put` ordered equal ranks differently. -/
theorem post_when_tied (a : Block A)
    (h : (eval (norm (P ++ S))).C + a.c * (eval (norm (P ++ S))).T ≤
      (eval (norm (P ++ .free a :: S))).C) :
    let V := eval (norm (P ++ S))
    let F := eval (norm (P ++ .free a :: S))
    F.C = V.C + a.c * V.T ∧ F.T = a.t * V.T ∧
      ∃ x, Schedule (P ++ S) x ∧ text x = text (norm (P ++ S)) ∧ eval x = V ∧
        Schedule (P ++ .free a :: S) (x ++ [a]) ∧ eval (x ++ [a]) = F := by
  obtain ⟨x, hx, ht, he⟩ := norm_realizable (P ++ S)
  have post := hx.release_last a
  have hm := post.multiplier
  have hc := post.charge
  have e : eval (x ++ [a]) = eval (norm (P ++ S)) * affine a := by
    rw [eval_append, he, show eval [a] = affine a by simp [eval]]
  rw [e, AffOp.mul_C, mul_comm] at hc
  have eq := le_antisymm hc h
  dsimp only
  refine ⟨eq, ?_, x, hx, ht, he, post, AffOp.ext hm.symm ?_⟩
  · rw [hm, e, AffOp.mul_T, mul_comm]; rfl
  · rw [eq, e, AffOp.mul_C, mul_comm]

namespace Arm

variable (d : Arm A) {i : ℕ}

private theorem offer_high (hi : i < d.n) {q : List (Step A)}
    (suffix : q <:+ (d.later i).filter (d.lower i)) {tail : List (Step A)}
    (high : Above (rank (d.job i)) (norm (q ++ tail))) : High (rank (d.job i)) (norm q) := by
  refine high_prefix (d.growth i hi) ?_ high.high
  intro b hb
  have m : Step.free b ∈ d.later i := (List.mem_filter.mp (suffix.subset hb)).1
  obtain ⟨valid, eq⟩ := d.job_at (List.drop_subset _ d.tape m)
  exact eq ▸ d.growth (d.id b) valid

/-- Offer at the release of `i` in the all-lower arm. Either there is an
optimal post-last schedule, or the pre offer is strictly cheaper and every
implied job occurs before the inserted job in the displayed physical witness. -/
theorem offer_alternative (hi : i < d.n) (g : Block A)
    (pending : ∀ e ∈ D, ∃ b, e = Step.free b ∧ rank b ≤ rank (d.job i)) :
    let a := d.job i
    let P := (d.prior i).filter (d.lower i)
    let S := (d.later i).filter (d.lower i)
    let T := S ++ .path g :: D
    let V := eval (norm (P ++ T))
    let F := eval (norm (P ++ .free a :: T))
    (F.C = V.C + a.c * V.T ∧ F.T = a.t * V.T ∧
      ∃ x, Schedule (P ++ T) x ∧ text x = text (norm (P ++ T)) ∧ eval x = V ∧
        Schedule (P ++ .free a :: T) (x ++ [a]) ∧ eval (x ++ [a]) = F) ∨
    (F.C = a.t * V.C + d.offset i ∧ F.T = a.t * V.T ∧ F.C < V.C + a.c * V.T ∧
      ∃ p q, S = p ++ q ∧ Low (rank a) (norm p) ∧ High (rank a) (norm q) ∧
        High (rank a) (norm (q ++ .path g :: D)) ∧
        ∃ x y, Schedule (P ++ p) x ∧ text x = text (norm (P ++ p)) ∧
          eval x = eval (norm (P ++ p)) ∧ (∀ j ∈ d.needed i, d.job j ∈ x) ∧
          Schedule (q ++ .path g :: D) y ∧ text y = text (norm (q ++ .path g :: D)) ∧
          eval y = eval (norm (q ++ .path g :: D)) ∧
          Schedule (P ++ T) (x ++ y) ∧ eval (x ++ y) = V ∧
          Schedule (P ++ .free a :: T) (x ++ a :: y) ∧ eval (x ++ a :: y) = F) := by
  let a := d.job i
  let P := (d.prior i).filter (d.lower i)
  let S := (d.later i).filter (d.lower i)
  let T := S ++ .path g :: D
  let V := eval (norm (P ++ T))
  let F := eval (norm (P ++ .free a :: T))
  rcases le_or_gt (V.C + a.c * V.T) F.C with tie | cheaper
  · exact Or.inl (post_when_tied (P := P) (S := T) a tie)
  have free : ∀ e ∈ D, ∃ b, e = Step.free b := by
    intro e m
    obtain ⟨b, hb, _⟩ := pending e m
    exact ⟨b, hb⟩
  have light : Light (rank a) (P ++ S ++ D) := by
    intro e m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact d.lower_light i (List.take_subset _ d.tape) _ m
      · exact d.lower_light i (List.drop_subset _ d.tape) _ m
    · obtain ⟨b, rfl, hb⟩ := pending _ m
      exact hb
  have alt := gate_alternative g a free light (fun _ suf h => d.offer_high hi suf h)
  rcases alt with ⟨post, _⟩ | ⟨p, q, split, low, high, gated, price, mass, witness⟩
  · change F = V * affine a at post
    rw [post, AffOp.mul_C, mul_comm] at cheaper
    exact (lt_irrefl _ cheaper).elim
  obtain ⟨x, y, hx, tx, ex, hs⟩ := witness
  refine Or.inr ⟨?_, mass, cheaper, p, q, split, low, high, gated, x, y, hx, tx, ex, ?_, hs⟩
  · rw [d.offset_at hi split low high, ← add_sub_assoc]
    exact price
  · intro j hj
    obtain ⟨hij, hjn, force⟩ := d.mem_needed.mp hj
    exact d.forced_in_prefix hi split high hx hij hjn force

end Arm
end
end JoinOrder.H2.Cutoff

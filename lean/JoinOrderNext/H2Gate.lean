import JoinOrderNext.H2Barrier
import JoinOrderNext.H2IK
import JoinOrderNext.H2Potential

/-! # The gate alternative at a release

Cut the inward input, including the gate and pending stream, at the rank of the
new job. Although `put` inserts before ties, the same cost is attained by placing
the job after all ties in the low prefix. This equality survives the entire outer
context, even when a path block pools across the cut. Only truncation of the high
suffix is left as a premise.
-/

namespace JoinOrder.H2.Cutoff

open Spine
noncomputable section
variable {A : Type*} {a b g : Block A} {r : ℚ} {u v w : List (Block A)}
  {P S D p q : List (Step A)}

theorem Schedule.append (h : Schedule p u) (k : Schedule q v) :
    Schedule (p ++ q) (u ++ v) := by
  induction h with
  | nil => exact k
  | path a _ ih => exact Schedule.path a ih
  | @free _ l m a _ ih =>
    rw [List.append_assoc] at ih ⊢
    exact Schedule.free a ih

/-- Make the newly released job last, without disturbing any earlier choice. -/
theorem Schedule.release_last (h : Schedule (P ++ p) w) (a : Block A) :
    Schedule (P ++ .free a :: p) (w ++ [a]) := by
  induction P generalizing w with
  | nil =>
    exact Schedule.free (l := w) (r := []) a (by simpa using h)
  | cons e P ih =>
    rw [List.cons_append] at h ⊢
    cases h with
    | path b h => exact Schedule.path b (ih h)
    | @free _ l m b h =>
      have k := ih h
      rw [List.append_assoc] at k ⊢
      exact Schedule.free b k

private theorem commute_tie (h : rank a = rank b) : affine a * affine b = affine b * affine a := by
  have e := (div_eq_div_iff a.cost.ne' b.cost.ne').mp h
  apply AffOp.ext
  · exact mul_comm _ _
  · simp only [AffOp.mul_C, affine]
    linarith only [e]

private theorem commute_ties (lo : Low (rank a) u) (hi : High (rank a) u) :
    affine a * eval u = eval u * affine a := by
  induction u with
  | nil => simp [eval]
  | cons b u ih =>
    have eq := le_antisymm (hi b List.mem_cons_self) (lo b List.mem_cons_self)
    rw [eval_cons, ← mul_assoc, commute_tie eq, mul_assoc, ih lo.tail hi.tail, mul_assoc]

private theorem put_gap (a : Block A) (ord : Ordered u) :
    ∃ x y, u = x ++ y ∧ put a u = x ++ a :: y ∧ Low (rank a) x ∧ High (rank a) y := by
  induction u with
  | nil => exact ⟨[], [], rfl, rfl, by simp [Low], by simp [High]⟩
  | cons b u ih =>
    rw [put]
    split
    · rename_i h
      obtain ⟨x, y, rfl, e, lo, hi⟩ := ih ord.tail
      exact ⟨b :: x, y, rfl, by rw [e]; rfl, lo.cons h.le, hi⟩
    · rename_i n
      have le := le_of_not_gt n
      exact ⟨[], _, rfl, rfl, by simp [Low],
        High.cons (fun c m => le.trans (ord.high c m)) le⟩

private theorem context_eval (hl : Light r P) (hu : Low r u) (hv : High r v) :
    eval (P.foldr Step.act (u ++ v)) = eval (P.foldr Step.act u) * eval v := by
  have k : Continuation r u (u ++ v) v :=
    ⟨u, [], v, by simp, rfl, hu, by simp [High], hv, by simp [text], by simp [eval]⟩
  exact (k.context P hl).values.2

/-- The actual `norm` puts the new bit first among inward ties. In value it
can be moved to the end of the inward low prefix, through any light context. -/
theorem release_eval (hl : Light (rank a) P) (lo : Low (rank a) (norm p))
    (hi : High (rank a) (norm q)) (hs : norm (p ++ q) = norm p ++ norm q) :
    eval (norm (P ++ .free a :: (p ++ q))) =
      eval (norm (P ++ p)) * affine a * eval (norm q) := by
  obtain ⟨x, y, e, ins, lx, hy⟩ := put_gap a (norm_ordered p)
  have ly : Low (rank a) y := fun b m => lo b (by rw [e]; exact List.mem_append_right _ m)
  have ha : High (rank a) (a :: (y ++ norm q)) := by
    apply High.cons _ le_rfl
    intro b m
    exact (List.mem_append.mp m).elim (hy b) (hi b)
  have fold (s : List (Step A)) : norm (P ++ s) = P.foldr Step.act (norm s) := List.foldr_append
  rw [fold, norm_cons, Step.act, hs, hi.put_append le_rfl, ins, List.append_assoc,
    List.cons_append, context_eval hl lx ha, fold p, e, context_eval hl lx hy,
    eval_cons, eval_append, ← mul_assoc (affine a), commute_ties ly hy]
  simp only [mul_assoc]

/-- Physical insertion after an entire inward low part. The same prefix and
suffix realize the old and new optimum; in particular this is a joint witness,
not two unrelated minimum-cost schedules. -/
theorem release_realized (hl : Light (rank a) (P ++ p)) (lo : Low (rank a) (norm p))
    (hi : High (rank a) (norm q)) (hs : norm (p ++ q) = norm p ++ norm q) :
    let V := eval (norm (P ++ (p ++ q)))
    let F := eval (norm (P ++ .free a :: (p ++ q)))
    let W := eval (norm (P ++ p))
    F.C = a.t * V.C + a.c * W.T - (a.t - 1) * W.C ∧ F.T = a.t * V.T ∧
    ∃ x y, Schedule (P ++ p) x ∧ text x = text (norm (P ++ p)) ∧ eval x = W ∧
      Schedule q y ∧ text y = text (norm q) ∧ eval y = eval (norm q) ∧
      Schedule (P ++ (p ++ q)) (x ++ y) ∧ eval (x ++ y) = V ∧
      Schedule (P ++ .free a :: (p ++ q)) (x ++ a :: y) ∧ eval (x ++ a :: y) = F := by
  have base := (append_barrier hl hi).2
  rw [List.append_assoc] at base
  have added := release_eval hl.left lo hi hs
  dsimp only
  rw [added, base]
  refine ⟨?_, ?_, ?_⟩
  · simp only [AffOp.mul_C, AffOp.mul_T, affine]; ring
  · simp only [AffOp.mul_T, affine]; ring
  obtain ⟨x, hx, tx, ex⟩ := norm_realizable (P ++ p)
  obtain ⟨y, hy, ty, ey⟩ := norm_realizable q
  refine ⟨x, y, hx, tx, ex, hy, ty, ey, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using hx.append hy
  · rw [eval_append, ex, ey]
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (hx.release_last a).append hy
  · rw [eval_append, eval_cons, ex, ey, mul_assoc]

private theorem put_mem (a : Block A) (u : List (Block A)) : a ∈ put a u := by
  induction u with
  | nil => simp [put]
  | cons b u ih =>
    rw [put]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact List.mem_cons_self

/-- A nonempty strictly high suffix cannot consist solely of light pending
jobs. Thus it starts at or before the gate itself, even with tied pending jobs. -/
private theorem suffix_gate (pending : ∀ e ∈ D, ∃ b, e = Step.free b) (hd : Light r D)
    (eq : S ++ .path g :: D = p ++ q) (hi : Above r (norm q)) (ne : q ≠ []) :
    ∃ t, S = p ++ t ∧ q = t ++ .path g :: D := by
  rcases List.append_eq_append_iff.mp eq with ⟨s, hp, hs⟩ | exactCut
  · cases s with
    | nil => exact ⟨[], by simpa using hp.symm, hs.symm⟩
    | cons e s =>
      have he := (List.cons.inj hs).2
      cases q with
      | nil => exact (ne rfl).elim
      | cons f q =>
        have hf : f ∈ D := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨b, rfl⟩ := pending _ hf
        have le : rank b ≤ r := hd _ hf
        exact (le.not_gt (hi b (put_mem b _))).elim
  · exact exactCut

private theorem gated_cut (g : Block A) (pending : ∀ e ∈ D, ∃ b, e = Step.free b)
    (hs : Light r S) (hd : Light r D) :
    Low r (norm (S ++ .path g :: D)) ∨
    ∃ p q, S = p ++ q ∧ Low r (norm p) ∧ Above r (norm (q ++ .path g :: D)) ∧
      norm (S ++ .path g :: D) = norm p ++ norm (q ++ .path g :: D) := by
  have light : Light r (S ++ .path g :: D) := by
    intro e m
    rcases List.mem_append.mp m with m | m
    · exact hs e m
    rcases List.mem_cons.mp m with rfl | m
    · trivial
    · exact hd e m
  obtain ⟨p, q, eq, lo, hi, split⟩ := cutoff light
  by_cases h : q = []
  · left; rw [eq, h, List.append_nil]; exact lo
  obtain ⟨t, ht, rfl⟩ := suffix_gate pending hd eq hi h
  exact Or.inr ⟨p, t, ht, lo, hi, split⟩

/-- At the release of `a`, either postpone it to the very end, or insert it
at an input cut strictly before the gate. The only external lemma needed is
that removing the gate from a strictly high inward suffix leaves it high. -/
theorem gate_alternative (g a : Block A) (pending : ∀ e ∈ D, ∃ b, e = Step.free b)
    (light : Light (rank a) (P ++ S ++ D))
    (htrunc : ∀ q : List (Step A), q <:+ S →
      Above (rank a) (norm (q ++ .path g :: D)) → High (rank a) (norm q)) :
    let T := S ++ .path g :: D
    let V := eval (norm (P ++ T))
    let F := eval (norm (P ++ .free a :: T))
    (F = V * affine a ∧ ∃ x, Schedule (P ++ T) x ∧ text x = text (norm (P ++ T)) ∧ eval x = V ∧
      Schedule (P ++ .free a :: T) (x ++ [a]) ∧ eval (x ++ [a]) = F) ∨
    ∃ p q, S = p ++ q ∧ Low (rank a) (norm p) ∧ High (rank a) (norm q) ∧
      High (rank a) (norm (q ++ .path g :: D)) ∧
      let W := eval (norm (P ++ p))
      F.C = a.t * V.C + a.c * W.T - (a.t - 1) * W.C ∧ F.T = a.t * V.T ∧
      ∃ x y, Schedule (P ++ p) x ∧ text x = text (norm (P ++ p)) ∧ eval x = W ∧
        Schedule (q ++ .path g :: D) y ∧ text y = text (norm (q ++ .path g :: D)) ∧
        eval y = eval (norm (q ++ .path g :: D)) ∧
        Schedule (P ++ T) (x ++ y) ∧ eval (x ++ y) = V ∧
        Schedule (P ++ .free a :: T) (x ++ a :: y) ∧ eval (x ++ a :: y) = F := by
  dsimp only
  rcases gated_cut g pending light.left.right light.right with lo | ⟨p, q, eq, lo, hi, split⟩
  · left
    have empty : High (rank a) (norm ([] : List (Step A))) := by simp [High]
    have post := release_eval light.left.left lo empty (by simp)
    simp only [List.append_nil, norm_nil, show eval ([] : List (Block A)) = 1 from rfl,
      mul_one] at post
    obtain ⟨x, hx, tx, ex⟩ := norm_realizable (P ++ (S ++ .path g :: D))
    refine ⟨post, x, hx, tx, ex, hx.release_last a, ?_⟩
    rw [post, eval_append, ex, show eval [a] = affine a by simp [eval]]
  · right
    have high := htrunc q (by rw [eq]; exact List.suffix_append ..) hi
    refine ⟨p, q, eq, lo, high, hi.high, ?_⟩
    have hp := light.left
    rw [eq, ← List.append_assoc] at hp
    rw [eq, List.append_assoc] at split ⊢
    exact release_realized hp.left lo hi.high split

end
end JoinOrder.H2.Cutoff

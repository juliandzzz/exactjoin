import JoinOrderNext.H2Potential

/-! # Exact insertion at every release, with ties
The potential is a sufficient statistic for inserting an independent job.
Track it only up to the new rank. Inserting the new job leaves these lower
potentials unchanged, even through arbitrary mandatory ancestors. -/

namespace JoinOrder.H2.Cutoff
open Spine
noncomputable section

variable {A : Type*} {a b : Block A} {r : ℚ} {u v : List (Block A)}
  {l p q s : List (Step A)}

theorem eval_put (a : Block A) (h : Ordered u) :
    (eval (put a u)).T = a.t * (eval u).T ∧
    (eval (put a u)).C = a.t * (eval u).C + a.c * potential u (rank a) := by
  induction u with
  | nil => simp [eval, put, affine, potential]
  | cons b u ih =>
    rw [put]
    split
    · rename_i lt
      obtain ⟨ht,hc⟩ := ih h.tail
      rw [potential_low lt.le]
      simp only [eval_cons, AffOp.mul_T, AffOp.mul_C, ht, hc, affine]
      have he : rank a * a.c = a.t - 1 := div_mul_cancel₀ _ a.cost.ne'
      exact ⟨by ring, by linarith only [congrArg (fun z => z * b.c) he]⟩
    · rename_i ge
      have hb := not_lt.mp ge
      have hi : High (rank a) (b :: u) := High.cons (fun x hx => hb.trans (h.high _ hx)) hb
      rw [high_potential hi]
      simp only [eval_cons, AffOp.mul_T, AffOp.mul_C, affine]
      exact ⟨trivial, by ring⟩

def Agree (r : ℚ) (u v : List (Block A)) := ∀ t ≤ r, potential u t = potential v t

theorem agree_insert (a : Block A) (h : Ordered u) : Agree (rank a) (put a u) u := by
  intro t ht
  rw [potential_put a h]
  split
  · rename_i ha
    rw [le_antisymm ht ha]
    have he : rank a * a.c = a.t - 1 := div_mul_cancel₀ _ a.cost.ne'
    rw [he]; ring
  · rfl

theorem high_agree (h : High r u) : Agree r u [] := by
  intro t ht
  exact high_potential (fun x hx => ht.trans (h _ hx))

theorem Agree.act (h : Agree r u v) (hu : Ordered u) (hv : Ordered v) (e : Step A) :
    Agree r (e.act u) (e.act v) := by
  intro t ht
  cases e with
  | path b => simp only [Step.act, potential_pool, h t ht]
  | free b =>
    simp only [Step.act, potential_put b hu, potential_put b hv, h t ht]
    split
    · rename_i hb; rw [h _ (hb.trans ht)]
    · rfl

theorem Agree.before (h : Agree r (norm p) (norm q)) (l : List (Step A)) :
    Agree r (norm (l ++ p)) (norm (l ++ q)) := by
  induction l with
  | nil => exact h
  | cons e l ih => exact ih.act (norm_ordered _) (norm_ordered _) e

theorem agree_trunc (p : List (Step A)) (h : High r (norm q)) :
    Agree r (norm (p ++ q)) (norm p) := by
  simpa using Agree.before (q := []) (high_agree h) p

theorem low_eval (h : Low r u) : potential u r = (eval u).T - r * (eval u).C := by
  induction u with
  | nil => simp [potential, eval]
  | cons a u ih =>
    rw [potential_low (h a List.mem_cons_self), ih h.tail]
    simp only [eval_cons, AffOp.mul_T, AffOp.mul_C, affine]; ring

/-- The gate may be replaced by *any* continuation above the cut,
including an empty continuation or one with omitted optional jobs. -/
theorem insert_price (a : Block A) (hl : Light (rank a) l) (hp : Low (rank a) (norm p))
    (hq : High (rank a) (norm q)) :
    let W := eval (norm (l ++ p))
    let F := eval (norm (l ++ (p ++ q)))
    let G := eval (norm (l ++ .free a :: (p ++ q)))
    G.T = a.t * F.T ∧ G.C = a.t * F.C + a.c * W.T - (a.t - 1) * W.C := by
  have h0 := agree_trunc p hq
  have ha : Agree (rank a) (norm (.free a :: (p ++ q))) (norm (p ++ q)) :=
    agree_insert a (norm_ordered _)
  induction l with
  | nil =>
    obtain ⟨ht,hc⟩ := eval_put a (norm_ordered (p ++ q))
    rw [h0 _ le_rfl, low_eval hp] at hc
    have he : rank a * a.c = a.t - 1 := div_mul_cancel₀ _ a.cost.ne'
    refine ⟨ht, ?_⟩
    simp only [List.nil_append, norm_cons, Step.act, hc]
    linarith only [congrArg (fun z => z * (eval (norm p)).C) he]
  | cons e l ih =>
    obtain ⟨ht,hc⟩ := ih hl.tail
    cases e with
    | path b =>
      simp only [List.cons_append, norm_cons, Step.act, eval_pool, AffOp.mul_T, AffOp.mul_C, ht, hc]
      exact ⟨by ring, by ring⟩
    | free b =>
      have hr : rank b ≤ rank a := hl _ List.mem_cons_self
      have h₁ := (ha.before l) _ hr
      have h₂ := (h0.before l) _ hr
      simp only [List.cons_append, norm_cons, Step.act, (eval_put b (norm_ordered _)).1,
        (eval_put b (norm_ordered _)).2, h₁, h₂, ht, hc]
      exact ⟨by ring, by ring⟩

/-- All schedules have a cut on either side of the rank. The cut used
in the shift is before a strictly higher barrier, even on ties. -/
theorem release_price (a : Block A) (hl : Light (rank a) l) (hs : Light (rank a) s) :
    ∃ p q, s = p ++ q ∧ Low (rank a) (norm p) ∧ Above (rank a) (norm q) ∧
      ∀ q', High (rank a) (norm q') →
        let W := eval (norm (l ++ p))
        let F := eval (norm (l ++ (p ++ q')))
        let G := eval (norm (l ++ .free a :: (p ++ q')))
        G.T = a.t * F.T ∧ G.C = a.t * F.C + a.c * W.T - (a.t - 1) * W.C := by
  obtain ⟨p,q,rfl,hp,hq,_⟩ := cutoff hs
  exact ⟨p,q,rfl,hp,hq,fun _ h => insert_price a hl hp h⟩

end
end JoinOrder.H2.Cutoff

import JoinOrderNext.H2Cutoff

/-! # Mandatory barriers and the affine insertion formula
Cut the inward ungated arm at the last mandatory block of rank at most
the inserted job. Every free block on the near side of a strict barrier
is included. Mandatory ancestors may pool through the barrier, but they
cannot change either the word or the charge of the earlier prefix. -/

namespace JoinOrder.H2.Cutoff
open Spine
noncomputable section

variable {A : Type*} {a b : Block A} {r : ℚ} {u v w : List (Block A)}

theorem Above.cons (hu : Above r u) (ha : r < rank a) : Above r (a :: u) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hm
  · exact ha
  · exact hu _ hm

theorem Above.pool_of_high (hu : Above r u) (ha : r < rank a) : Above r (pool a u) := by
  induction u generalizing a with
  | nil => simpa [Above, pool]
  | cons b u ih =>
    rw [pool]; split
    · exact ih hu.tail (strict_fuse ha (hu b List.mem_cons_self).le)
    · exact hu.cons ha

theorem pool_split (a : Block A) (hl : Low r u) (hh : Above r v) :
    (Low r (pool a u) ∧ pool a (u ++ v) = pool a u ++ v) ∨ Above r (pool a (u ++ v)) := by
  induction u generalizing a with
  | nil =>
    by_cases small : rank a ≤ r
    · exact Or.inl ⟨by simpa [Low, pool], hh.high.pool_of_low small⟩
    · exact Or.inr (hh.pool_of_high (not_le.mp small))
  | cons b u ih =>
    simp only [List.cons_append, pool]
    by_cases c : rank b < rank a
    · rw [ite_eq_left c, ite_eq_left c]; exact ih (fuse a b) hl.tail
    · rw [ite_eq_right c, ite_eq_right c]
      exact Or.inl ⟨hl.cons ((not_lt.mp c).trans (hl b List.mem_cons_self)), rfl⟩

def Light (r : ℚ) (s : List (Step A)) := ∀ e ∈ s, Small r e

variable {s l p q : List (Step A)}

theorem Light.tail {e : Step A} (h : Light r (e :: s)) : Light r s :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem Light.left (h : Light r (p ++ q)) : Light r p :=
  fun _ m => h _ (List.mem_append_left _ m)

theorem Light.right (h : Light r (p ++ q)) : Light r q :=
  fun _ m => h _ (List.mem_append_right _ m)

/-- The threshold cut is a cut of the *input* path, not just of the
output lists. In particular it is computed without a gate. -/
theorem cutoff (h : Light r s) : ∃ p q, s = p ++ q ∧ Low r (norm p) ∧
    Above r (norm q) ∧ norm s = norm p ++ norm q := by
  induction s with
  | nil => exact ⟨[],[],rfl,by simp [Low],by simp [Above],rfl⟩
  | cons e s ih =>
    obtain ⟨p,q,rfl,hp,hq,eq⟩ := ih h.tail
    cases e with
    | free x =>
      have hx : rank x ≤ r := h _ List.mem_cons_self
      refine ⟨.free x :: p,q,rfl,hp.put hx,hq,?_⟩
      simp only [norm_cons, Step.act, eq, hq.high.put_append hx]
    | path x =>
      rcases pool_split x hp hq with ⟨hb,he⟩ | hb
      · refine ⟨.path x :: p,q,rfl,hb,hq,?_⟩
        simp only [norm_cons, Step.act, eq, he]
      · refine ⟨[],_,rfl,by simp [Low],?_,rfl⟩
        simpa only [norm_cons, Step.act, eq] using hb

/-- Truncating a stream to its low blocks commutes with inserting a
new low free job and with mandatory pooling, up to a possibly new high
remainder. This relation also tracks both expanded words and charges. -/
def Continuation (r : ℚ) (u v w : List (Block A)) : Prop :=
  ∃ l p q, u = l ++ p ∧ v = l ++ q ∧ Low r l ∧ High r p ∧ High r q ∧
    text q = text p ++ text w ∧ eval q = eval p * eval w

theorem Continuation.values (h : Continuation r u v w) :
    text v = text u ++ text w ∧ eval v = eval u * eval w := by
  obtain ⟨l,p,q,rfl,rfl,_,_,_,ht,he⟩ := h
  simp only [text_append, eval_append, ht, he, mul_assoc, List.append_assoc, and_self]

theorem Continuation.put (h : Continuation r u v w) (ha : rank a ≤ r) :
    Continuation r (put a u) (put a v) w := by
  obtain ⟨l,p,q,rfl,rfl,hl,hp,hq,ht,he⟩ := h
  exact ⟨Cutoff.put a l,p,q,hp.put_append ha l,hq.put_append ha l,hl.put ha,hp,hq,ht,he⟩

theorem Continuation.pool (h : Continuation r u v w) (a : Block A) :
    Continuation r (pool a u) (pool a v) w := by
  obtain ⟨l,p,q,rfl,rfl,hl,hp,hq,ht,he⟩ := h
  induction l generalizing a with
  | nil =>
    by_cases small : rank a ≤ r
    · exact ⟨[a],p,q,hp.pool_of_low small,hq.pool_of_low small, by simpa [Low],hp,hq,ht,he⟩
    · have ha := le_of_not_ge small
      refine ⟨[],_,_,rfl,rfl,by simp [Low],hp.pool_of_high ha,hq.pool_of_high ha,?_,?_⟩
      · simp [ht]
      · simp [he, mul_assoc]
  | cons b l ih =>
    simp only [List.cons_append, Cutoff.pool]
    by_cases c : rank b < rank a
    · rw [ite_eq_left c, ite_eq_left c]; exact ih (fuse a b) hl.tail
    · rw [ite_eq_right c, ite_eq_right c]
      have ha := (not_lt.mp c).trans (hl b List.mem_cons_self)
      exact ⟨a :: b :: l,p,q,rfl,rfl,hl.cons ha,hp,hq,ht,he⟩

theorem Continuation.context (h : Continuation r u v w) (l : List (Step A)) (hl : Light r l) :
    Continuation r (l.foldr Step.act u) (l.foldr Step.act v) w := by
  induction l with
  | nil => exact h
  | cons e l ih =>
    cases e with
    | path x => exact (ih hl.tail).pool x
    | free x => exact (ih hl.tail).put (hl _ List.mem_cons_self)

theorem high_separator (hl : Light r l) (hv : High r v) :
    text (l.foldr Step.act v) = text (norm l) ++ text v ∧
    eval (l.foldr Step.act v) = eval (norm l) * eval v := by
  have h : Continuation r [] v v :=
    ⟨[],[],v,rfl,rfl,by simp [Low],by simp [High],hv,by simp [text],by simp [eval]⟩
  exact (h.context l hl).values

theorem append_barrier (hl : Light r l) (hq : High r (norm q)) :
    text (norm (l ++ q)) = text (norm l) ++ text (norm q) ∧
    eval (norm (l ++ q)) = eval (norm l) * eval (norm q) := by
  simpa only [norm, List.foldr_append] using high_separator hl hq

/-- Order a marked job last among ties of the inward low prefix. The
stable choice gives the same price as ordering it first. -/
theorem affine_insert (hl : Light (rank a) l) (hp : Low (rank a) (norm p))
    (hq : High (rank a) (norm q)) (hs : norm (p ++ q) = norm p ++ norm q) :
    let W := eval (norm (l ++ p))
    let F := eval (norm (l ++ (p ++ q)))
    let G := eval (l.foldr Step.act (norm p ++ a :: norm q))
    G.C = a.t * F.C + a.c * W.T - (a.t - 1) * W.C ∧ G.T = a.t * F.T ∧
    text (l.foldr Step.act (norm p ++ a :: norm q)) =
      text (norm (l ++ p)) ++ a.word ++ text (norm q) := by
  have e (v : List (Block A)) (hv : High (rank a) v) : Continuation (rank a) (norm p) (norm p ++ v) v :=
    ⟨norm p,[],v,by simp,rfl,hp,by simp [High],hv,by simp [text],by simp [eval]⟩
  have hbase := ((e (norm q) hq).context l hl).values.2
  have hnew := ((e (a :: norm q) (hq.cons le_rfl)).context l hl).values
  rw [← hs] at hbase
  dsimp only
  simp only [norm, List.foldr_append] at hbase hnew ⊢
  rw [hnew.1, hnew.2, hbase]
  simp only [text_cons, List.append_assoc, eval_cons, AffOp.mul_C, AffOp.mul_T, affine]
  exact ⟨by ring, by ring, trivial⟩

end
end JoinOrder.H2.Cutoff

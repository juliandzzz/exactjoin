import JoinOrderNext.H2Cutoff

/-! # Schedules and realization of the normalized arm

The input blocks are indivisible. A mandatory path block precedes the entire
suffix; a released free block may be inserted at any gap in its schedule.
`Expansion` remembers how the normalized compounds split into original blocks,
so a later insertion never needs to split a compound. No injectivity of the
text labels, or even nonemptiness of block texts, is required.
-/

namespace JoinOrder.H2.Cutoff

noncomputable section
variable {A : Type*}

inductive Schedule : List (Step A) → List (Block A) → Prop
  | nil : Schedule [] []
  | path {s : List (Step A)} {w : List (Block A)} (a : Block A) :
      Schedule s w → Schedule (.path a :: s) (a :: w)
  | free {s : List (Step A)} {l r : List (Block A)} (a : Block A) :
      Schedule s (l ++ r) → Schedule (.free a :: s) (l ++ a :: r)

inductive Expansion : List (Block A) → List (Block A) → Prop
  | nil : Expansion [] []
  | cons {a : Block A} {u p w : List (Block A)} :
      text p = a.word → eval p = affine a → Expansion u w → Expansion (a :: u) (p ++ w)

variable {a b : Block A} {u v w l r : List (Block A)}

theorem Expansion.realizes (h : Expansion u w) : text w = text u ∧ eval w = eval u := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons ht he _ ih => simp only [text_append, eval_append, ht, he, ih.1, ih.2, text_cons,
      eval_cons, and_self]

private theorem Expansion.singleton (a : Block A) (h : Expansion u w) :
    Expansion (a :: u) (a :: w) := by
  exact Expansion.cons (p := [a]) (by simp [text]) (by simp [eval]) h

private theorem expand_pool (h : Expansion u w) (ht : text l = a.word) (he : eval l = affine a) :
    Expansion (pool a u) (l ++ w) := by
  induction h generalizing l a with
  | nil => exact Expansion.cons ht he Expansion.nil
  | @cons b bs p w ht' he' tail ih =>
    rw [pool]
    split
    · rw [← List.append_assoc]
      exact ih (by simp only [text_append, ht, ht', fuse])
        (by simp only [eval_append, affine_fuse, he, he'])
    · exact Expansion.cons ht he (Expansion.cons ht' he' tail)

private theorem expand_put (h : Expansion u w) (a : Block A) :
    ∃ l r, w = l ++ r ∧ Expansion (put a u) (l ++ a :: r) := by
  induction h with
  | nil => exact ⟨[], [], rfl, Expansion.singleton a Expansion.nil⟩
  | @cons b bs p w ht he tail ih =>
    rw [put]
    split
    · obtain ⟨l, r, rfl, e⟩ := ih
      exact ⟨p ++ l, r, (List.append_assoc ..).symm, by
        rw [List.append_assoc]; exact Expansion.cons ht he e⟩
    · exact ⟨[], _, rfl, Expansion.singleton a (Expansion.cons ht he tail)⟩

theorem norm_expansion (s : List (Step A)) :
    ∃ w, Schedule s w ∧ Expansion (norm s) w := by
  induction s with
  | nil => exact ⟨[], Schedule.nil, Expansion.nil⟩
  | cons e s ih =>
    obtain ⟨w, hw, h⟩ := ih
    cases e with
    | path a =>
      exact ⟨_, Schedule.path a hw, expand_pool (l := [a]) (a := a) h
        (by simp [text]) (by simp [eval])⟩
    | free a =>
      obtain ⟨l, r, rfl, e⟩ := expand_put h a
      exact ⟨_, Schedule.free a hw, e⟩

theorem norm_realizable (s : List (Step A)) :
    ∃ w, Schedule s w ∧ text w = text (norm s) ∧ eval w = eval (norm s) := by
  obtain ⟨w, hw, h⟩ := norm_expansion s
  exact ⟨w, hw, h.realizes⟩

/-- Nondecreasing ranks, with no restriction on the order of tied blocks. -/
def Ordered (u : List (Block A)) := u.Pairwise (fun a b => rank a ≤ rank b)

theorem Ordered.tail (h : Ordered (a :: u)) : Ordered u :=
  (List.pairwise_cons.mp h).2

theorem Ordered.high (h : Ordered (a :: u)) : High (rank a) u :=
  (List.pairwise_cons.mp h).1

theorem Ordered.cons (h : Ordered (b :: u)) (le : rank a ≤ rank b) : Ordered (a :: b :: u) := by
  apply List.pairwise_cons.mpr
  exact ⟨High.cons (fun c m => le.trans (h.high c m)) le, h⟩

theorem Ordered.pool (h : Ordered u) (a : Block A) : Ordered (Cutoff.pool a u) := by
  induction u generalizing a with
  | nil => simp [Ordered, Cutoff.pool]
  | cons b u ih =>
    rw [Cutoff.pool]
    split
    · exact ih h.tail _
    · exact h.cons (le_of_not_gt (by assumption))

private theorem high_put (h : High (rank b) u) (le : rank b ≤ rank a) :
    High (rank b) (put a u) := by
  induction u with
  | nil => exact High.cons (by simp [High]) le
  | cons c u ih =>
    rw [put]
    split
    · exact High.cons (ih h.tail) (h _ List.mem_cons_self)
    · exact h.cons le

theorem Ordered.put (h : Ordered u) (a : Block A) : Ordered (Cutoff.put a u) := by
  induction u with
  | nil => simp [Ordered, Cutoff.put]
  | cons b u ih =>
    rw [Cutoff.put]
    split
    · rename_i lt
      exact List.pairwise_cons.mpr ⟨high_put h.high lt.le, ih h.tail⟩
    · exact h.cons (le_of_not_gt (by assumption))

theorem norm_ordered (s : List (Step A)) : Ordered (norm s) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons e s ih =>
    cases e with
    | path a => exact ih.pool a
    | free a => exact ih.put a

end
end JoinOrder.H2.Cutoff

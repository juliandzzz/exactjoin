import JoinOrderNext.H2IKWeave

/-! # Exact IKKBZ normalization for a flat arm

Mandatory prefixing closes the foreign gaps crossed by each inversion and
then fuses. For a released job, temporarily treat its occurrence as foreign,
normalize the remainder, and put the job back by adjacent exchanges. Thus the
same realized schedule is optimal against *every* interleaved foreign stream,
not merely when run alone.
-/

namespace JoinOrder.H2.Cutoff

noncomputable section
variable {A : Type*} {a b : Block A} {l r u v w f z : List (Block A)} {s : List (Step A)}

theorem refine_pool (a : Block A) (u : List (Block A)) : Refines (pool a u) (a :: u) := by
  induction u generalizing a with
  | nil => exact Refines.refl _
  | cons b u ih =>
    rw [pool]
    split
    · rename_i h
      exact (ih _).trans (refine_fuse h.le)
    · exact Refines.refl _

private theorem put_front (a : Block A) (u : List (Block A)) : Refines (put a u) (a :: u) := by
  induction u with
  | nil => exact Refines.refl _
  | cons b u ih =>
    rw [put]
    split
    · rename_i h
      exact (ih.cons b).trans (refine_swap h.le)
    · exact Refines.refl _

private theorem pass_left (h : High (rank a) l) : Refines (a :: (l ++ r)) (l ++ a :: r) := by
  induction l with
  | nil => exact Refines.refl _
  | cons b l ih =>
    exact (refine_swap (h b List.mem_cons_self)).trans ((ih h.tail).cons b)

theorem Ordered.refine_put (h : Ordered (l ++ r)) (a : Block A) :
    Refines (Cutoff.put a (l ++ r)) (l ++ a :: r) := by
  induction l with
  | nil => exact put_front a r
  | cons b l ih =>
    rw [List.cons_append, Cutoff.put]
    split
    · exact (ih h.tail).cons b
    · rename_i n
      have le := le_of_not_gt n
      have hall : High (rank a) (b :: l) := by
        apply High.cons _ le
        intro c hc
        exact le.trans (Ordered.high (u := l ++ r) h c (List.mem_append_left _ hc))
      exact pass_left hall

theorem Refines.free (h : Refines u (l ++ r)) (hu : Ordered u) (a : Block A) :
    Refines (put a u) (l ++ a :: r) := by
  intro f w hw
  obtain ⟨p, q, x, y, rfl, rfl, hx, hy⟩ := hw.extract
  obtain ⟨z, hz, bz⟩ := h (hx.append (Weave.right a hy))
  obtain ⟨u₁, u₂, z₁, z₂, rfl, rfl, left, right⟩ := hz.flip.extract
  obtain ⟨v, hv, bv⟩ := hu.refine_put a (left.flip.append (Weave.left a right.flip))
  exact ⟨v, hv, bv.trans bz⟩

/-- Uniform comparison against any competing schedule, preserving the
foreign sequence exactly, including all repeated occurrences. -/
theorem Schedule.normalize (hw : Schedule s w) : Refines (norm s) w := by
  induction hw with
  | nil => exact Refines.refl _
  | path a _ ih => exact (refine_pool a _).trans (ih.cons a)
  | free a _ ih => exact ih.free (norm_ordered _) a

theorem Schedule.better (hw : Schedule s w) : Better (norm s) w := by
  obtain ⟨z, hz, bz⟩ := hw.normalize (Weave.self w)
  rwa [hz.flip.empty] at bz

theorem Schedule.charge (hw : Schedule s w) : (eval (norm s)).C ≤ (eval w).C :=
  hw.better.cost

theorem Schedule.multiplier (hw : Schedule s w) : (eval (norm s)).T = (eval w).T :=
  hw.better.mass

/-- Reopen normalized compounds only after exchanging entire blocks. -/
theorem Expansion.weave (e : Expansion u w) (h : Weave u f z) :
    ∃ v, Weave w f v ∧ text v = text z ∧ eval v = eval z := by
  induction e generalizing f z with
  | nil => exact ⟨_, h, rfl, rfl⟩
  | @cons a bs p w ht he _ ih =>
    obtain ⟨g, k, y, rfl, rfl, hy⟩ := h.head
    obtain ⟨v, hv, tv, ev⟩ := ih hy
    refine ⟨_, (hv.prepend_left p).prepend_right g, ?_, ?_⟩
    · simp only [text_append, text_cons, tv, ht]
    · simp only [eval_append, eval_cons, ev, he]

/-- A fixed physical expansion realizes the normalized solution uniformly
against arbitrary foreign contexts. -/
theorem norm_uniform (s : List (Step A)) :
    ∃ w, Schedule s w ∧ text w = text (norm s) ∧ eval w = eval (norm s) ∧
      ∀ ⦃u f z⦄, Schedule s u → Weave u f z →
        ∃ x y, Weave (norm s) f x ∧ Weave w f y ∧ text y = text x ∧ eval y = eval x ∧ Better y z := by
  obtain ⟨w, hw, e⟩ := norm_expansion s
  refine ⟨w, hw, e.realizes.1, e.realizes.2, ?_⟩
  intro u f z hu hz
  obtain ⟨x, hx, bx⟩ := hu.normalize hz
  obtain ⟨y, hy, ht, he⟩ := e.weave hx
  exact ⟨x, y, hx, hy, ht, he, ⟨by rw [he, bx.mass], by rw [he]; exact bx.cost⟩⟩

/-- `norm` is a physically attainable optimum with the common multiplier. -/
theorem norm_optimal (s : List (Step A)) :
    (∃ w, Schedule s w ∧ text w = text (norm s) ∧ eval w = eval (norm s)) ∧
    ∀ w, Schedule s w → (eval (norm s)).C ≤ (eval w).C ∧ (eval (norm s)).T = (eval w).T :=
  ⟨norm_realizable s, fun _ hw => ⟨hw.charge, hw.multiplier⟩⟩

end
end JoinOrder.H2.Cutoff

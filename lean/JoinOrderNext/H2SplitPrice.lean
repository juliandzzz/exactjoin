import JoinOrderNext.H2DivideCuts

/-! # Exact prices at a pair of physical boundaries

The negative computation is independent of the two outer assignments.
Its mixed coefficient pays for the junction and the deferred contractions.
All further payments are charged at its assignment-independent final mass. -/

namespace JoinOrder.H2
open Chain Spine Cutoff Finset
open scoped Classical
noncomputable section
variable {A : Type*} {a b c d p q r f : Tape A} {u v w j : List (Block A)}

namespace Cutoff

/-- The interface of mandatory-chunk compression, before numbering jobs. -/
structure Compresses (a t : Tape A) : Prop where
  bound : t.length ≤ a.length
  inward : ∀ ⦃p u⦄, Locked a p u → ∃ q v, Divide t q v ∧ run q = run p ∧ v.Perm u
  outward : ∀ ⦃q v⦄, Divide t q v → ∃ p u, Locked a p u ∧ run p = run q ∧ u.Perm v

private theorem high_norm (h : High 0 u) : High 0 (norm (u.map Step.free)) := by
  have lift (x : Block A) (hx : 0 ≤ rank x) (t : List (Block A)) (ht : High 0 t) :
      High 0 (put x t) := by
    induction t with
    | nil => exact ht.cons hx
    | cons a t ih =>
      rw [put]; split
      · exact (ih ht.tail).cons (ht _ List.mem_cons_self)
      · exact ht.cons hx
  induction u with
  | nil => exact h
  | cons a u ih => exact lift a (h _ List.mem_cons_self) _ (ih h.tail)

private theorem inner_low (h : Divide (innerTape b) q w) : Low 0 w := by
  have mem {s q : Tape A} {w : List (Block A)} (h : Divide s q w) (x : Block A)
      (hx : x ∈ w) : Step.free x ∈ s := by
    induction h with
    | nil => contradiction
    | path _ _ ih | pre _ _ ih => exact List.mem_cons_of_mem _ (ih hx)
    | post a _ ih =>
      rcases List.mem_cons.mp hx with rfl | m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih m)
  exact fun x hx => (inner_neg b x (mem h x hx)).le

private theorem separate_post (hq : Divide (innerTape b) q w) (hr : Divide (innerTape d) r j)
    (hu : High 0 u) (hv : High 0 v) :
    run ((u ++ fixedPost b ++ w ++ (v ++ fixedPost d ++ j)).map Step.free) =
      run ((w ++ j).map Step.free) * run ((u ++ v ++ (fixedPost b ++ fixedPost d)).map Step.free) := by
  have h : (u ++ fixedPost b ++ w ++ (v ++ fixedPost d ++ j)).Perm
      ((w ++ j) ++ (u ++ v ++ (fixedPost b ++ fixedPost d))) := by
    apply List.perm_iff_count.mpr; intro x; simp only [List.count_append]; omega
  have light : Light 0 ((w ++ j).map Step.free) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (List.mem_append.mp hx).elim (inner_low hq _) (inner_low hr _)
  have high : High 0 (u ++ v ++ (fixedPost b ++ fixedPost d)) := by
    intro e he
    rcases List.mem_append.mp he with m | m
    · exact (List.mem_append.mp m).elim (hu _) (hv _)
    · exact (List.mem_append.mp m).elim (fixed_high b _) (fixed_high d _)
  rw [run_free_perm h, List.map_append]
  exact (append_barrier light (high_norm high)).2

end Cutoff

namespace Stage

variable (e : Stage A)

/-- The local proof obligations for this particular split. The two exact
inequalities on the negative part use *all* positive outer parameters. -/
structure Split (a b c d : Tape A) : Prop where
  left : Compresses a e.left.tape
  right : Compresses c e.right.tape
  fixed : e.fixed = fixedPost b ++ fixedPost d
  bound : e.neg.length ≤ (innerTape b).length + (innerTape d).length
  mass : Envelope.mass e.seed e.neg = (run (innerTape b)).T * (run (innerTape d)).T
  inner : ∀ X, Envelope.Pos X → ∀ z, Flat (innerTape b) (innerTape d) X z ↔
    ∃ k ∈ e.raw, k.price X ≤ z

def input (p f : Tape A) := Envelope.point false (run p).T (run f).T

theorem input_pos (p f : Tape A) : Envelope.Pos (input p f) :=
  Envelope.pos_point _ (run_pos _) (run_pos _)

def extras (p f : Tape A) (u v : List (Block A)) : ℚ :=
  (run p).C + (run f).C + (run p).T * (run f).T * Envelope.mass e.seed e.neg *
    (run ((u ++ v ++ e.fixed).map Step.free)).C

def unindexed (k : Envelope.Plan) (p f : Tape A) (u v : List (Block A)) : ℚ :=
  k.price (input p f) + e.extras p f u v

variable {e}

theorem Split.sized (h : e.Split a b c d) {n : ℕ} (size : (a ++ b).length + (c ++ d).length ≤ n) :
    e.Sized n := by
  unfold Sized
  rw [h.fixed, List.length_append]
  simp only [List.length_append] at size
  have := h.bound; have := h.left.bound; have := h.right.bound
  have := split_length b; have := split_length d; omega

theorem Split.payment (h : e.Split a b c d) (hu : High 0 u) (hv : High 0 v)
    (hq : Divide (innerTape b) q w) (hr : Divide (innerTape d) r j) (p f : Tape A) :
    Delivery.price (Delivery.cut b p q u w) (Delivery.cut d f r v j) =
      pairPrice q r w j (input p f) + e.extras p f u v := by
  have hm : (run ((w ++ j).map Step.free)).T =
      (run (w.map Step.free)).T * (run (j.map Step.free)).T := by
    rw [List.map_append, run_append_T]
  simp only [Delivery.price, Delivery.cut, pairPrice, extras, input, Envelope.point,
    Bool.false_eq_true, ite_false, ite_true, separate_post hq hr hu hv, AffOp.mul_C, AffOp.mul_T,
    h.fixed, h.mass, hq.mass, hr.mass, hm]
  ring

theorem unindexed_congr (e : Stage A) (k : Envelope.Plan) {p f x y : Tape A}
    {u v l m : List (Block A)} (hx : run x = run p) (hy : run y = run f)
    (hl : l.Perm u) (hm : m.Perm v) : e.unindexed k x y l m = e.unindexed k p f u v := by
  simp only [unindexed, input, extras, hx, hy, run_free_perm ((hl.append hm).append_right e.fixed)]

theorem Split.assignments (h : e.Split a b c d) (z : ℚ) :
    CutPrice a b c d z ↔ ∃ k ∈ e.raw, ∃ p u f v, Divide e.left.tape p u ∧
      Divide e.right.tape f v ∧ e.unindexed k p f u v ≤ z := by
  constructor
  · rintro ⟨p,u,q,w,f,v,r,j,hp,hf,hq,hr,le⟩
    rw [h.payment hp.2 hf.2 hq hr] at le
    obtain ⟨k,hk,hprice⟩ := (h.inner _ (input_pos p f) _).mp
      ⟨_,_,_,_,hq,hr,le_sub_iff_add_le.mpr le⟩
    obtain ⟨_,_,hx,ex,el⟩ := h.left.inward hp
    obtain ⟨_,_,hy,ey,em⟩ := h.right.inward hf
    exact ⟨_,hk,_,_,_,_,hx,hy,(e.unindexed_congr k ex ey el em).trans_le
      (le_sub_iff_add_le.mp hprice)⟩
  · rintro ⟨k,hk,x,l,y,m,hx,hy,le⟩
    obtain ⟨p,u,hp,ex,el⟩ := h.left.outward hx
    obtain ⟨f,v,hf,ey,em⟩ := h.right.outward hy
    rw [← e.unindexed_congr k ex ey el em] at le
    obtain ⟨q,w,r,j,hq,hr,le⟩ := (h.inner _ (input_pos p f) _).mpr
      ⟨_,hk,le_sub_iff_add_le.mpr le⟩
    exact ⟨_,_,_,_,_,_,_,_,hp,hf,hq,hr,(h.payment hp.2 hf.2 hq hr p f).trans_le
      (le_sub_iff_add_le.mp le)⟩

end Stage
end
end JoinOrder.H2

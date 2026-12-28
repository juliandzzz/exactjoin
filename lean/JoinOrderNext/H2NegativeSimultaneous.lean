import JoinOrderNext.H2NegativeUniform

/-! # Simultaneous optimality at a marked release

A stage separates a core (the mandatory continuation with all still locked
descendants) from a variable legal front through the release. Earlier jobs
not in the front remain free to interleave with the core in any legal foreign
order. Their only rank restriction is that they are low. This permits an
arbitrary system of release constraints on the front and arbitrary outtree
precedence in the core.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

variable {op : A → SpineOp} {r : ℚ} {k : A → Bool} {l w u v : List A}

private theorem filtered_perm (k : A → Bool) (xs : List A) :
    xs.Perm (xs.filter (other k) ++ xs.filter k) :=
  (List.filter_append_perm k xs).symm.trans List.perm_append_comm

private theorem align_score (hr : r < 0) (lo : LeftLow op r l) (hi : RightHigh op r w)
    (fix : (l ++ w).filter k = l ++ w) (e : u.filter k ++ v = l ++ w)
    (low : ∀ a ∈ u.filter (other k), Low op r a) :
    ∃ p : List A, p.filter k = l ∧ p.filter (other k) = u.filter (other k) ∧ H op r p ≤ H op r u := by
  rcases List.append_eq_append_iff.mp e with ⟨z, el, _⟩ | ⟨z, eu, ew⟩
  · have fz : z.filter k = z := List.filter_eq_self.mpr fun a ha =>
      List.filter_eq_self.mp fix a (by simp [el, ha])
    refine ⟨u ++ z, by rw [List.filter_append, fz, el], ?_, ?_⟩
    · have h : z.filter (other k) = [] := by rw [← fz, filter_other]
      rw [List.filter_append, h, List.append_nil]
    · rw [H_append]; exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (word op u).hT (sub_nonpos.mpr (lo _ _ el)))
  · have high : RightHigh op r z := by
      intro x y he; apply hi x (y ++ v); rw [ew, he, List.append_assoc]
    obtain ⟨p, hp, hf, hc⟩ := align eu high low
    refine ⟨p, hp, hf, ?_⟩
    have perm : u.Perm (p ++ z) := by
      have h := filtered_perm k u
      rw [eu, ← hf, ← hp, ← List.append_assoc] at h
      exact h.trans ((filtered_perm k p).symm.append_right _)
    calc
      H op r p ≤ H op r (p ++ z) := by
        rw [H_append]; exact le_add_of_nonneg_right (mul_nonneg (word op p).hT
          (sub_nonneg.mpr (high z [] (by simp))))
      _ ≤ H op r u := by
        unfold H; rw [word_perm op perm]
        linarith only [mul_le_mul_of_nonpos_left hc hr.le]

structure Stage (A : Type*) where
  core : Core A
  prior : List A
  allow : List A → List A → Prop

namespace Stage

variable (D : Stage A)

/-- The first list ends at the release. The second lists the early jobs
still outstanding, in their relative order in the continuation. -/
def Front (f e : List A) : Prop := (f ++ e).Perm D.prior ∧ D.allow f e

def EarlyLow (op : A → SpineOp) (r : ℚ) : Prop :=
  ∀ f e, D.Front f e → ∀ a ∈ e, Low op r a

/-- A physically feasible cut, anywhere at or after the release. -/
def Cut (P S : List A) : Prop :=
  ∃ f x, P = f ++ x ∧ D.Front f ((x ++ S).filter (other D.core.keep)) ∧ D.core.Valid (x ++ S)

def Aligned (l P : List A) : Prop :=
  ∃ f p, P = f ++ p ∧ D.Front f (p.filter (other D.core.keep)) ∧ p.filter D.core.keep = l

variable {D} {P S Q : List A}

theorem Cut.perm (h : D.Cut P S) : (P ++ S).Perm (D.prior ++ D.core.jobs) := by
  obtain ⟨f, x, rfl, hf, hv⟩ := h
  rw [List.append_assoc]
  apply ((filtered_perm D.core.keep (x ++ S)).append_left f).trans
  rw [← List.append_assoc]
  exact hf.1.append hv.1

theorem Cut.last (h : D.Cut P S) : D.Cut (P ++ S) [] := by
  obtain ⟨f, x, rfl, hf, hv⟩ := h
  exact ⟨f, x ++ S, List.append_assoc .., by rw [List.append_nil]; exact hf,
    by rw [List.append_nil]; exact hv⟩

theorem Aligned.perm (h : D.Aligned l P) : P.Perm (D.prior ++ l) := by
  obtain ⟨f, p, rfl, hf, rfl⟩ := h
  apply ((filtered_perm D.core.keep p).append_left f).trans
  rw [← List.append_assoc]
  exact hf.1.append_right _

private theorem Aligned.cut (h : D.Aligned l P) (n : Normal D.core op r (l ++ w)) :
    D.Cut P w := by
  obtain ⟨f, p, rfl, hf, hp⟩ := h
  have hw : w.filter D.core.keep = w := List.filter_eq_self.mpr fun a ha =>
    List.filter_eq_self.mp n.fixed a (List.mem_append_right _ ha)
  have ho : w.filter (other D.core.keep) = [] := by rw [← hw, filter_other]
  refine ⟨f, p, rfl, by rw [List.filter_append, ho, List.append_nil]; exact hf, ?_⟩
  unfold Core.Valid; rw [List.filter_append, hp, hw]
  exact ⟨n.perm, n.legal⟩

private theorem Cut.align_charge (h : D.Cut P S) (early : D.EarlyLow op r)
    (n : Normal D.core op r (l ++ w)) (hi : RightHigh op r w) :
    ∃ U, D.Aligned l U ∧ (word op (U ++ w)).C ≤ (word op (P ++ S)).C := by
  obtain ⟨f, x, rfl, hf, hv⟩ := h
  obtain ⟨y, hy, he, hc⟩ := n.charge _ hv
  obtain ⟨p, hp, hg, hle⟩ := align hy hi (he.symm ▸ early _ _ hf)
  refine ⟨f ++ p, ⟨f, p, rfl, by rw [hg, he]; exact hf, hp⟩, ?_⟩
  rw [List.append_assoc, List.append_assoc, word_append, word_append op f (x ++ S),
    AffOp.mul_C, AffOp.mul_C]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hle.trans hc) (word op f).hT) _

private theorem Cut.align_prefix (h : D.Cut P S) (hr : r < 0) (early : D.EarlyLow op r)
    (n : Normal D.core op r (l ++ w)) (lo : LeftLow op r l) (hi : RightHigh op r w) :
    ∃ U, D.Aligned l U ∧ H op r U ≤ H op r P := by
  obtain ⟨f, x, rfl, hf, hv⟩ := h
  obtain ⟨u, v, eq, eu, ev, hc⟩ := n.score _ _ hv
  let z := u ++ v.filter (other D.core.keep)
  have h : z.filter (other D.core.keep) = (x ++ S).filter (other D.core.keep) := by
    unfold z; rw [List.filter_append, filter_twice, eu, ev, List.filter_append]
  have e : z.filter D.core.keep ++ v.filter D.core.keep = l ++ w := by
    unfold z; rw [List.filter_append, other_filter, List.append_nil, ← List.filter_append, eq]
  have low := early _ _ hf
  have lv : ∀ a ∈ v.filter (other D.core.keep), Low op r a := by
    rw [ev]; intro a ha; exact low a (by simp [ha])
  obtain ⟨p, hp, he, hle⟩ := align_score hr lo hi n.fixed e (h.symm ▸ low)
  refine ⟨f ++ p, ⟨f, p, rfl, by rw [he, h]; exact hf, hp⟩, ?_⟩
  rw [H_append, H_append op r f x]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (hle.trans ((H_low lv u).trans hc)) _) (word op f).hT) _

/-- A single feasible schedule minimizes the previous charge and has a cut
minimizing `T - r C` over *all* feasible prefixes through the release. -/
theorem simultaneous (hr : r < 0) (early : D.EarlyLow op r) (feas : D.Cut P S) :
    ∃ U V, D.Cut U V ∧ ∀ X Y, D.Cut X Y →
      (word op (U ++ V)).C ≤ (word op (X ++ Y)).C ∧ H op r U ≤ H op r X := by
  obtain ⟨f, x, _, hf, hv⟩ := feas
  obtain ⟨L, hn⟩ := normalize D.core op hr hv
  obtain ⟨l, w, rfl, lo, hi⟩ := rank_cut op r L
  have start : D.Cut (f ++ x) S := ⟨f, x, rfl, hf, hv⟩
  obtain ⟨U, hu, _⟩ := start.align_charge early hn hi
  let pool := (D.prior ++ l).permutations.toFinset.filter (D.Aligned l)
  have mem (Y : List A) : Y ∈ pool ↔ D.Aligned l Y := by
    simp only [pool, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    exact ⟨And.right, fun h => ⟨h.perm, h⟩⟩
  obtain ⟨W, hw, opt⟩ := Finset.exists_min_image pool (fun Y => (word op Y).C)
    ⟨U, (mem U).mpr hu⟩
  have hal := (mem W).mp hw
  have dominates (Y : List A) (hy : D.Aligned l Y) :
      (word op W).T = (word op Y).T ∧ (word op W).C ≤ (word op Y).C :=
    ⟨word_perm op (hal.perm.trans hy.perm.symm), opt Y ((mem Y).mpr hy)⟩
  refine ⟨W, w, hal.cut hn, ?_⟩
  intro X Y h
  constructor
  · obtain ⟨Q, hq, hc⟩ := h.align_charge early hn hi
    obtain ⟨eq, le⟩ := dominates Q hq
    apply le_trans _ hc
    simp only [word_append, AffOp.mul_C, eq]; exact add_le_add_left le _
  · obtain ⟨Q, hq, hc⟩ := h.align_prefix hr early hn lo hi
    obtain ⟨eq, le⟩ := dominates Q hq
    apply le_trans _ hc
    unfold H; rw [eq]; linarith only [mul_le_mul_of_nonpos_left le hr.le]

end Stage

end
end JoinOrder.H2.Negative

import JoinOrderNext.H2NegativeGate

/-! # Recovering the ordinary topological release model

Specialize the front to a release vertex in a rooted precedence tree. The
core consists of its strict descendants. A cut is then exactly a split of a
topological permutation containing the marked vertex on the left. Only the
jobs outside the mandatory predecessor path need a rank restriction.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

namespace Stage

/-- The selected core is the strict descendant subtree of a marked release.
Outside jobs do not depend on it. The only possible parent of a selected job
outside the core is the release itself. -/
structure AtRelease (D : Stage A) (a : A) : Prop where
  free : ∀ i ∈ D.prior, D.core.keep i = false
  nodup : D.prior.Nodup
  mark : a ∈ D.prior
  allow : ∀ f e, D.allow f e ↔ a ∈ f ∧ (f ++ e).Pairwise (fun i j => ¬ D.core.req i j)
  rooted : ∀ i ∈ D.core.jobs, Depends D.core.req (D.prior ++ D.core.jobs) i a
  sep : ∀ i ∈ D.prior, ∀ j ∈ D.core.jobs, ¬ D.core.req i j
  parent : ∀ i ∈ D.core.jobs, ∀ j ∈ D.prior, D.core.req i j → j = a

/-- Precedence after adjoining a fresh independent job `i` released by `a`. -/
def InsertReq (D : Stage A) (a i x y : A) : Prop :=
  (x = i ∧ y = a) ∨ (x ≠ i ∧ y ≠ i ∧ D.core.req x y)

def Physical (D : Stage A) (a i : A) (xs : List A) : Prop :=
  xs.Perm (i :: (D.prior ++ D.core.jobs)) ∧ xs.Pairwise (fun x y => ¬D.InsertReq a i x y)

namespace AtRelease

variable {D : Stage A} {a : A} (h : D.AtRelease a) {P S : List A}
include h

/-- Any outstanding earlier job is off the path to the release. -/
theorem early {op : A → SpineOp} {r : ℚ}
    (low : ∀ b ∈ D.prior, b = a ∨ Depends D.core.req D.prior a b ∨ Low op r b) :
    D.EarlyLow op r := by
  intro f e hf b hb
  obtain ⟨ha, le⟩ := (h.allow f e).mp hf.2
  rcases low b (hf.1.subset (List.mem_append_right _ hb)) with eq | path | l
  · exact ((List.nodup_append.mp (hf.1.symm.nodup h.nodup)).2.2 _ ha _ hb eq.symm).elim
  · exact ((Depends.precedes hf.1 le path ha).2 hb).elim
  · exact l

private theorem prior_filters {f : List A} (hf : f ⊆ D.prior) :
    f.filter D.core.keep = [] ∧ f.filter (other D.core.keep) = f := by
  constructor
  · exact List.filter_eq_nil_iff.mpr fun i hi => by simp [h.free _ (hf hi)]
  · exact List.filter_eq_self.mpr fun i hi => by simp [other, h.free _ (hf hi)]

private theorem legal (cut : D.Cut P S) :
    (P ++ S).Pairwise (fun i j => ¬ D.core.req i j) ∧ a ∈ P := by
  have perm := cut.perm
  obtain ⟨f, x, rfl, hf, v⟩ := cut
  obtain ⟨ha, foreign⟩ := (h.allow _ _).mp hf.2
  have pf := h.prior_filters (f := f) fun _ hi => hf.1.subset (List.mem_append_left _ hi)
  have prior : ((f ++ x ++ S).filter (other D.core.keep)).Pairwise (fun i j => ¬ D.core.req i j) := by
    rw [List.append_assoc, List.filter_append, pf.2]; exact foreign
  have core : ((f ++ x ++ S).filter D.core.keep).Pairwise (fun i j => ¬ D.core.req i j) := by
    rw [List.append_assoc, List.filter_append, pf.1, List.nil_append]; exact v.2
  have anchor : (f ++ x ++ S).Pairwise (fun i j => D.core.keep i = true → j ≠ a) := by
    rw [List.append_assoc, List.pairwise_append]
    have hf0 : ∀ i ∈ f, D.core.keep i ≠ true := List.filter_eq_nil_iff.mp pf.1
    refine ⟨(List.pairwise_iff_getElem.mpr ?_), List.pairwise_iff_getElem.mpr ?_,
      fun i hi _ _ hk => (hf0 i hi hk).elim⟩
    · exact fun _ _ _ _ _ hk => (hf0 _ (List.getElem_mem _) hk).elim
    · intro i j _ hj _ _ he
      have hx : a ∈ x ++ S := he ▸ List.getElem_mem (l := x ++ S) hj
      have mem : a ∈ (x ++ S).filter (other D.core.keep) :=
        List.mem_filter.mpr ⟨hx, by simp [other, h.free a h.mark]⟩
      exact (List.nodup_append.mp (hf.1.symm.nodup h.nodup)).2.2 a ha a mem rfl
  have all := List.pairwise_and_iff.mpr ⟨List.pairwise_filter.mp prior,
    List.pairwise_and_iff.mpr ⟨List.pairwise_filter.mp core, anchor⟩⟩
  refine ⟨all.imp_of_mem ?_, List.mem_append_left _ ha⟩
  intro i j hi hj rel e
  rcases List.mem_append.mp (perm.subset hi) with pi | ci <;>
    rcases List.mem_append.mp (perm.subset hj) with pj | cj
  · exact rel.1 (by simp [other, h.free _ pi]) (by simp [other, h.free _ pj]) e
  · exact h.sep _ pi _ cj e
  · exact rel.2.2 (List.filter_eq_self.mp D.core.fixed i ci) (h.parent _ ci _ pj e)
  · exact rel.2.1 (List.filter_eq_self.mp D.core.fixed i ci)
      (List.filter_eq_self.mp D.core.fixed j cj) e

theorem cut_iff : D.Cut P S ↔
    (P ++ S).Perm (D.prior ++ D.core.jobs) ∧
    (P ++ S).Pairwise (fun i j => ¬ D.core.req i j) ∧ a ∈ P := by
  constructor
  · exact fun c => ⟨c.perm, h.legal c⟩
  rintro ⟨perm, leg, ha⟩
  obtain ⟨f, x, rfl⟩ := List.mem_iff_append.mp ha
  have sub : f ++ [a] ⊆ D.prior := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rw [List.append_assoc] at perm leg
      rcases List.mem_append.mp (perm.subset (List.mem_append_left _ hi)) with pi | ci
      · exact pi
      · exact ((Depends.precedes perm leg (h.rooted i ci) hi).2 (by simp)).elim
    · simpa using (List.mem_singleton.mp hi).symm ▸ h.mark
  rw [List.append_cons, List.append_assoc (f ++ [a])] at perm leg
  have fp := h.prior_filters sub
  have pp := h.prior_filters (f := D.prior) (fun _ hm => hm)
  have ff : D.core.jobs.filter (other D.core.keep) = [] := by rw [← D.core.fixed, filter_other]
  have pc := perm.filter D.core.keep
  have pu := perm.filter (other D.core.keep)
  have lc := leg.filter D.core.keep
  have lu := leg.filter (other D.core.keep)
  simp only [List.filter_append, pp.1, fp.1, D.core.fixed, List.nil_append] at pc lc
  simp only [List.filter_append, pp.2, fp.2, ff, List.append_nil] at pu lu
  rw [← List.filter_append] at pu lu pc lc
  exact ⟨f ++ [a], x, List.append_cons .., ⟨pu, (h.allow _ _).mpr ⟨by simp, lu⟩⟩, pc, lc⟩

/-- Insertion at these cuts enumerates exactly the physical placements
of a new leaf: even the legal ordering is not supplied as a certificate. -/
theorem inserted_iff {i : A} (fresh : i ∉ D.prior ++ D.core.jobs) :
    D.Cut P S ↔ D.Physical a i (P ++ i :: S) := by
  rw [h.cut_iff]
  have pm : (P ++ i :: S).Perm (i :: (D.prior ++ D.core.jobs)) ↔
      (P ++ S).Perm (D.prior ++ D.core.jobs) :=
    ⟨fun p => (List.perm_middle.symm.trans p).cons_inv,
      fun p => List.perm_middle.trans (p.cons _)⟩
  unfold Physical; rw [pm, and_congr_right_iff]
  intro perm
  have np : ∀ x ∈ P, x ≠ i := fun _ hx e => fresh (e ▸ perm.subset (List.mem_append_left _ hx))
  have ns : ∀ x ∈ S, x ≠ i := fun _ hx e => fresh (e ▸ perm.subset (List.mem_append_right _ hx))
  have orig {x y : A} (hx : x ≠ i) (hy : y ≠ i) : D.InsertReq a i x y ↔ D.core.req x y := by
    simp [InsertReq, hx, hy]
  have nodup : (P ++ S).Nodup := by
    apply perm.symm.nodup
    refine h.nodup.append D.core.nodup (List.disjoint_left.mpr ?_)
    intro x hx hy
    have e := List.filter_eq_self.mp D.core.fixed x hy
    simp [h.free _ hx] at e
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨⟨lp, ls, lc⟩, ha⟩
    refine ⟨lp.imp_of_mem (fun hx hy e t => e ((orig (np _ hx) (np _ hy)).mp t)), ⟨?_,
      ls.imp_of_mem (fun hx hy e t => e ((orig (ns _ hx) (ns _ hy)).mp t))⟩, ?_⟩
    · intro x hx hx'
      have he : x = a := by simpa [InsertReq] using hx'
      exact (List.nodup_append.mp nodup).2.2 _ ha _ hx he.symm
    · intro x hx y hy e
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [InsertReq, np _ hx] at e
      · exact lc x hx y hy ((orig (np _ hx) (ns _ hy)).mp e)
  · rintro ⟨lp, ⟨ha, ls⟩, lc⟩
    refine ⟨⟨lp.imp_of_mem (fun hx hy e t => e ((orig (np _ hx) (np _ hy)).mpr t)),
      ls.imp_of_mem (fun hx hy e t => e ((orig (ns _ hx) (ns _ hy)).mpr t)), ?_⟩, ?_⟩
    · exact fun x hx y hy e => lc x hx y (List.mem_cons_of_mem _ hy)
        ((orig (np _ hx) (ns _ hy)).mpr e)
    · have mem := perm.symm.subset (List.mem_append_left _ h.mark)
      exact (List.mem_append.mp mem).resolve_right (fun hs => ha a hs (.inl ⟨rfl, rfl⟩))

end AtRelease
end Stage

end
end JoinOrder.H2.Negative

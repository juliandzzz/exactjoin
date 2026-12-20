import JoinOrderNext.H2NegativeSimultaneous

/-! # Gate deletion on a release continuation

A gate is appended above an arbitrary pending outtree. Deleting its cone
preserves exactly the feasible prefixes avoiding the gate. Conversely a prefix
containing the gate has already used every mandatory ancestor. Post-gate low
rank therefore follows from the job data, not a threshold hypothesis.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

def Depends (R : A → A → Prop) (xs : List A) : A → A → Prop :=
  Relation.TransGen (fun a b => R a b ∧ b ∈ xs)

theorem Depends.precedes {R : A → A → Prop} {p s xs : List A} {a b : A}
    (perm : (p ++ s).Perm xs) (legal : (p ++ s).Pairwise (fun i j => ¬ R i j))
    (path : Depends R xs a b) (ha : a ∈ p) : b ∈ p ∧ b ∉ s := by
  have direct {u v : A} (hu : u ∈ p) (e : R u v ∧ v ∈ xs) : v ∈ p ∧ v ∉ s := by
    have hn : v ∉ s := fun hv => (List.pairwise_append.mp legal).2.2 _ hu _ hv e.1
    exact ⟨(List.mem_append.mp (perm.symm.subset e.2)).resolve_right hn, hn⟩
  induction path with
  | single e => exact direct ha e
  | tail _ e ih => exact direct ih.1 e

namespace Core

variable {K : Core A} {a b : A} {xs ys : List A}

/-- A nonempty path of prerequisites in the selected core. -/
abbrev Needs (K : Core A) : A → A → Prop := Depends K.req K.jobs

theorem Valid.ancestor (v : K.Valid (xs ++ ys)) (h : K.Needs a b)
    (ha : a ∈ xs.filter K.keep) : b ∈ xs.filter K.keep ∧ b ∉ ys.filter K.keep := by
  obtain ⟨perm, leg⟩ := v
  rw [List.filter_append] at perm leg
  exact h.precedes perm leg ha

end Core

namespace Stage

/-- All structure below the gate is fixed by `B`. Neither the multiplier
of the gate nor the charges and number of its descendants enter `B`. -/
structure Gate (B D : Stage A) (g : A) (pending : List A) : Prop where
  prior : B.prior = D.prior
  allow : B.allow = D.allow
  keep : B.core.keep = D.core.keep
  free : ∀ a ∈ D.prior, D.core.keep a = false
  jobs : D.core.jobs.Perm (B.core.jobs ++ g :: pending)
  req : ∀ a ∈ B.core.jobs, ∀ b ∈ B.core.jobs, B.core.req a b ↔ D.core.req a b
  sep : ∀ a ∈ B.core.jobs, ∀ b ∈ g :: pending, ¬ D.core.req a b
  order : (g :: pending).Pairwise (fun a b => ¬ D.core.req a b)
  locked : ∀ a ∈ pending, D.core.Needs a g

/-- Every job except the gate and its mandatory ancestors is low. -/
def Light (D : Stage A) (g : A) (op : A → SpineOp) (r : ℚ) : Prop :=
  ∀ a ∈ D.core.jobs, a = g ∨ D.core.Needs g a ∨ Low op r a

variable {B D : Stage A} {g : A} {pending P S : List A} {op : A → SpineOp} {r : ℚ}

namespace Gate

variable (h : Gate B D g pending)
include h

private theorem kept : (g :: pending).filter D.core.keep = g :: pending := by
  apply List.filter_eq_self.mpr
  exact fun a ha => List.filter_eq_self.mp D.core.fixed a
    (h.jobs.symm.subset (List.mem_append_right _ ha))

private theorem fresh (a : A) (ha : a ∈ B.core.jobs) (b : A) (hb : b ∈ g :: pending) : a ≠ b :=
  (List.nodup_append.mp (h.jobs.nodup D.core.nodup)).2.2 a ha b hb

private theorem front (f e : List A) : B.Front f e ↔ D.Front f e := by
  unfold Front; rw [h.prior, h.allow]

/-- Appending the gate and its pending descendants realizes every ungated cut. -/
theorem extend (c : B.Cut P S) : D.Cut P (S ++ g :: pending) ∧ g ∉ P := by
  have hn : g ∉ P := by
    intro hg
    rcases List.mem_append.mp (c.perm.subset (List.mem_append_left S hg)) with hp | hp
    · rw [h.prior] at hp
      have ht := List.filter_eq_self.mp h.kept g (by simp)
      simp [h.free _ hp] at ht
    · exact h.fresh g hp g (by simp) rfl
  refine ⟨?_, hn⟩
  obtain ⟨f, x, rfl, hf, hv⟩ := c
  obtain ⟨perm, legal⟩ := hv
  rw [h.keep] at perm legal hf
  have ho : (g :: pending).filter (other D.core.keep) = [] := by rw [← h.kept, filter_other]
  refine ⟨f, x, rfl, ?_, ?_⟩
  · rw [← List.append_assoc, List.filter_append, ho, List.append_nil]
    exact (h.front _ _).mp hf
  · unfold Core.Valid; rw [← List.append_assoc, List.filter_append, h.kept]
    refine ⟨(perm.append_right _).trans h.jobs.symm, List.pairwise_append.mpr ⟨?_, h.order, ?_⟩⟩
    · exact legal.imp_of_mem fun ha hb he hd =>
        he ((h.req _ (perm.subset ha) _ (perm.subset hb)).mpr hd)
    · exact fun a ha b hb => h.sep a (perm.subset ha) b hb

/-- Conversely no pending descendant can already have been scheduled at
a cut that avoids its gate. -/
theorem project (c : D.Cut P S) (hg : g ∉ P) : ∃ T, B.Cut P T := by
  obtain ⟨f, x, rfl, hf, hv⟩ := c
  let k := fun a => decide (a ∉ g :: pending)
  have yes (a : A) (ha : a ∈ g :: pending) : D.core.keep a = true :=
    List.filter_eq_self.mp h.kept a ha
  have xs : x.filter k = x := by
    apply List.filter_eq_self.mpr
    intro a ha; apply decide_eq_true; intro he
    rcases List.mem_cons.mp he with rfl | hm
    · exact hg (List.mem_append_right _ ha)
    · exact hg (List.mem_append_right _ (List.mem_filter.mp (hv.ancestor (h.locked _ hm)
        (List.mem_filter.mpr ⟨ha, yes _ he⟩)).1).1)
  have no : (g :: pending).filter k = [] := List.filter_eq_nil_iff.mpr fun a ha => by
    exact fun h0 => of_decide_eq_true h0 ha
  have base : B.core.jobs.filter k = B.core.jobs := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true (fun hb => h.fresh a ha a hb rfl)
  have pf := List.Perm.filter k (hv.1.trans h.jobs)
  rw [List.filter_append (p := k), base, no, List.append_nil] at pf
  have eq : (x ++ S.filter k).filter D.core.keep = ((x ++ S).filter D.core.keep).filter k := by
    rw [List.filter_comm, List.filter_append (p := k), xs]
  refine ⟨S.filter k, f, x, rfl, ?_, ?_⟩
  · rw [h.keep, h.front]
    have e : (x ++ S.filter k).filter (other D.core.keep) = (x ++ S).filter (other D.core.keep) := by
      rw [← show (x ++ S).filter k = x ++ S.filter k by rw [List.filter_append, xs],
        List.filter_comm, List.filter_eq_self]
      intro a ha; apply decide_eq_true; intro hb
      have ht := (List.mem_filter.mp ha).2; simp [other, yes _ hb] at ht
    rw [e]; exact hf
  · unfold Core.Valid; rw [h.keep, eq]
    exact ⟨pf, (hv.2.filter k).imp_of_mem fun ha hb he hd =>
      he ((h.req _ (pf.subset ha) _ (pf.subset hb)).mp hd)⟩

/-- The suffix after the gate consists only of jobs of rank at most `r`. -/
theorem low_suffix (early : D.EarlyLow op r) (light : D.Light g op r)
    (c : D.Cut P S) (hg : g ∈ P) : ∀ a ∈ S, Low op r a := by
  obtain ⟨f, x, rfl, hf, hv⟩ := c
  have ht := List.filter_eq_self.mp h.kept g (by simp)
  have hgx : g ∈ x.filter D.core.keep := by
    refine List.mem_filter.mpr ⟨(List.mem_append.mp hg).resolve_left ?_, ht⟩
    intro hm; have he := h.free _ (hf.1.subset (List.mem_append_left _ hm))
    simp [he] at ht
  intro a ha
  by_cases hk : D.core.keep a = true
  · have hm : a ∈ S.filter D.core.keep := List.mem_filter.mpr ⟨ha, hk⟩
    have hd := hv.1.symm.nodup D.core.nodup
    have pa := hv.1.subset (List.mem_filter.mpr ⟨List.mem_append_right _ ha, hk⟩)
    rw [List.filter_append] at hd
    rcases light a pa with eq | path | low
    · exact ((List.nodup_append.mp hd).2.2 g hgx a hm eq.symm).elim
    · exact ((hv.ancestor path hgx).2 hm).elim
    · exact low
  · exact early _ _ hf _ (List.mem_filter.mpr ⟨List.mem_append_right _ ha, by simp [other, hk]⟩)

end Gate

end Stage

end
end JoinOrder.H2.Negative

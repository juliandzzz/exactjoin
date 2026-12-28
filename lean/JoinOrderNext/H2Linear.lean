import JoinOrderNext.H2Compiler

/-! # Explicit one-seed candidates

The ungated half of the same topological fold computes a replacement for
the abstract one-seed IK witness. Its input is a single greedy traversal.
No order is selected by comparing complete plan costs. -/

namespace JoinOrder.H2
open AlgebraComplete QueryGraph JoinTree Cutoff Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V} (d : Factors p)
  (hg : (queryGraph p).IsAcyclic) (hf : d.floor = 0)
  (hb : ∀ v, 0 < d.base v) (he : ∀ e, 0 < d.edge e)

namespace One

def sequence (a b : V) : List V :=
  let root := fun _ : V => a
  let initial := Visit.grow p root univ (Fintype.card V) (Cut.seed a b).leafSet
  Forest.order (Incoming p root) a initial (Forest.vertex d hb he root)

include hg hf in
theorem sequence_optimal {a b : V} {l : List V}
    (h : IsValidPlan p ((Cut.seed a b).caterpillar l)) :
    let t := (Cut.seed a b).caterpillar (sequence d hb he a b)
    IsValidPlan p t ∧ COut p t ≤ COut p ((Cut.seed a b).caterpillar l) := by
  let root := fun _ : V => a
  let initial := Visit.grow p root univ (Fintype.card V) (Cut.seed a b).leafSet
  have base := on_caterpillar_base (on_univ_iff_valid.mpr h)
  have hr : Ready p root (Cut.seed a b).leafSet l :=
    ready_of_cat (on_univ_iff_valid.mpr h) (by simp [root,Cut.seed])
  have all : (Cut.seed a b).leafSet ∪ l.toFinset = univ := (caterpillar_leafSet ..).symm.trans h.1.2
  obtain ⟨ready,eq⟩ := Visit.finish hr all
  have full : IsFullPlan ((Cut.seed a b).caterpillar initial) :=
    ⟨(ready.on_cat base).2.1,(caterpillar_leafSet ..).trans eq⟩
  have perm := full_jobs full
  have ord := (ready.order hg).2.2
  obtain ⟨ordered,legal,least⟩ := Forest.order_spec (Incoming p root) a initial
    (Forest.vertex d hb he root) (fun _ => rfl) (perm.symm.nodup (nodup_toList _)) ord
    (fun _ _ _ a b => a.unique hg b)
  have replay := ready_of_order (ordered.trans perm)
    (fun v hv => (ready.order hg).2.1 v (ordered.subset hv)) legal
  have cost := least l ((full_jobs h.1).trans perm.symm) (hr.order hg).2.2
  rw [Forest.eval_vertices d hg hb he replay, Forest.eval_vertices d hg hb he hr] at cost
  refine ⟨valid_of_ready base replay (ordered.trans perm),?_⟩
  rw [(hr.eval d hg hf base).2]
  exact (replay.eval d hg hf base).2.trans_le
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (d.card_nn _)))

end One

def direct (e : V × V) : JoinTree V :=
  if e.1 = e.2 then .leaf e.1
  else (Cut.seed e.1 e.2).caterpillar (One.sequence d hb he e.1 e.2)

include hf in
theorem direct_iff (e : V × V) (z : ℚ) :
    (IsValidPlan p (linear d hg e) ∧ COut p (linear d hg e) ≤ z) ↔
    IsValidPlan p (direct d hb he e) ∧ COut p (direct d hb he e) ≤ z := by
  unfold linear direct
  split
  · rfl
  constructor
  · rintro ⟨h,le⟩
    obtain ⟨good,c⟩ := One.sequence_optimal d hg hf hb he h
    exact ⟨good,c.trans le⟩
  · rintro ⟨h,le⟩
    obtain ⟨good,c⟩ := (One.blocks_spec d hg e.1 e.2).optimal hg hf h
    exact ⟨good,c.trans le⟩

end
end JoinOrder.H2

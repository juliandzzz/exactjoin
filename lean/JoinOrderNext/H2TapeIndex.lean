import JoinOrderNext.H2FlatLaws

/-! # Indexing an actual tape and reifying masks

Sort free occurrences by decreasing rank. Only free labels need be unique;
in particular the same coefficients, and even the same path step, can recur. -/

namespace JoinOrder.H2.Cutoff
open Chain Finset
open scoped Classical
noncomputable section
variable {A : Type*} {s t : Tape A} {b : Block A}

theorem mem_freeList : b ∈ freeList s ↔ Step.free b ∈ s := by
  rw [freeList, List.mem_filterMap]
  constructor
  · rintro ⟨a|a,h,e⟩
    · contradiction
    · cases e; exact h
  · exact fun h => ⟨_,h,rfl⟩

theorem FreeUnique.left (h : FreeUnique (s ++ t)) : FreeUnique s := by
  unfold FreeUnique freeList at h ⊢
  rw [List.filterMap_append] at h
  exact (List.nodup_append.mp h).1

theorem FreeUnique.right (h : FreeUnique (s ++ t)) : FreeUnique t := by
  unfold FreeUnique freeList at h ⊢
  rw [List.filterMap_append] at h
  exact (List.nodup_append.mp h).2.1

/-- The neutral fallback only totalizes out-of-range lookups. -/
private def dummy (A : Type*) : Block A := ⟨⟨1, 1, zero_lt_one, zero_lt_one⟩, []⟩

private def locateFree (b : Block A) : Tape A → ℕ
  | [] => 0
  | .path _ :: t => locateFree b t + 1
  | .free a :: t => if a = b then 0 else locateFree b t + 1

private theorem locate_eq (h : FreeUnique (s ++ .free b :: t)) :
    locateFree b (s ++ .free b :: t) = s.length := by
  induction s with
  | nil => simp [locateFree]
  | cons e s ih =>
    cases e with
    | path a => exact congrArg Nat.succ (ih h)
    | free a =>
      have hn : a ∉ freeList (s ++ .free b :: t) ∧ FreeUnique (s ++ .free b :: t) :=
        List.nodup_cons.mp h
      have ne : a ≠ b := fun he => hn.1 (mem_freeList.mpr (by simp [he]))
      simp [locateFree, ne, ih hn.2]

/-- No ordering oracle is assumed in the constructor: the sorted job and
location arrays are computed from the tape. -/
def indexTape (s : Tape A) (hu : FreeUnique s)
    (hg : ∀ a, Step.free a ∈ s → 0 ≤ rank a) : Arm A := by
  let cmp := fun a b : Block A => decide (rank b ≤ rank a)
  let jobs := (freeList s).mergeSort cmp
  have hp : jobs.Perm (freeList s) := List.mergeSort_perm ..
  have hn := hp.symm.nodup hu
  have ord : jobs.Pairwise (fun a b => cmp a b = true) := by
    apply List.pairwise_mergeSort
    · simpa [cmp] using (fun a b c (x : rank b ≤ rank a) (y : rank c ≤ rank b) => y.trans x)
    · intro a b; simpa [cmp] using le_total (rank b) (rank a)
  let job (i : ℕ) := jobs[i]?.getD (dummy A)
  have get (i : ℕ) (hi : i < jobs.length) : job i = jobs[i] := by
    simp [job, List.getElem?_eq_getElem hi]
  have mem (i : ℕ) (hi : i < jobs.length) : Step.free (job i) ∈ s :=
    mem_freeList.mp (hp.subset (by rw [get i hi]; exact List.getElem_mem _))
  refine ⟨s, jobs.length, fun a => jobs.idxOf a, job, fun i => locateFree (job i) s,
    ?_, ?_, ?_, ?_, fun i h => hg _ (mem i h)⟩
  · intro i hi
    obtain ⟨l,r,h⟩ := List.mem_iff_append.mp (mem i hi)
    have eq : locateFree (job i) s = l.length := by
      rw [h]; exact locate_eq (h ▸ hu)
    rw [eq, h]; simp
  · intro i hi
    rw [get i hi, hn.idxOf_getElem]
  · intro l b r e
    have hi := List.idxOf_lt_length_iff.mpr (hp.symm.subset (mem_freeList.mpr
      (show Step.free b ∈ s from by rw [e]; simp)))
    have he := (get _ hi).trans (List.getElem_idxOf hi)
    exact ⟨hi, by rw [he,e]; exact locate_eq (e ▸ hu), he⟩
  · intro i j hij hj
    have hi := hij.trans hj
    rw [get i hi, get j hj]
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp ord i j hi hj hij)

namespace Arm
variable (d : Arm A)

def keptTape (M : Mask) := d.tape.filter (d.active M 0)
def rest (M : Mask) := (d.tape.filter (d.deferred M)).map Step.block

theorem rest_eq (M : Mask) : (d.rest M).map Step.free = d.tape.filter (d.deferred M) := by
  unfold rest
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  rintro (a | b) h
  · exact (Bool.false_ne_true (List.mem_filter.mp h).2).elim
  · rfl

theorem divide (M : Mask) : Divide d.tape (d.keptTape M) (d.rest M) := by
  unfold keptTape rest
  generalize d.tape = s
  induction s with
  | nil => exact .nil
  | cons e s ih =>
    cases e with
    | path a => exact .path a ih
    | free a =>
      by_cases h : d.id a ∈ M
      · simpa [active, retain, deferred, h] using Divide.pre a ih
      · simpa [active, retain, deferred, h, Step.block] using Divide.post a ih

/-- Improve an arbitrary assignment by a mask of the indexed tape. -/
theorem reassign {p : Tape A} {u : List (Block A)} (h : Divide d.tape p u)
    (g : Block A) (v : List (Block A)) :
    ∃ M ⊆ range d.n, d.via g (v.map Step.free) M ≤
      (run p * (affine g * run ((u ++ v).map Step.free))).C := by
  obtain ⟨x, hx, _, e⟩ := norm_realizable (d.gateTape g (v.map Step.free))
  obtain ⟨M, hm, le⟩ := d.pull g hx
  exact ⟨M, hm, (le.trans_eq (congrArg Spine.AffOp.C e)).trans (h.gate_le g v)⟩

end Arm
end
end JoinOrder.H2.Cutoff

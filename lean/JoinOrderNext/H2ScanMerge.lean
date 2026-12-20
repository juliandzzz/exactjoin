import JoinOrderNext.H2ScanDefs

/-! # Sorted scans with two distinguished right jobs

Insert pending blocks without reordering left offers. Cutting the trace at
the lower job first leaves a common prefix for both settings of the higher
job, including when their ranks agree. -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset

variable {A : Type*} (d : Arm A)

private theorem before_of_rank {a b : Block A} (h : rank a ≤ rank b) :
    Before a.toJob b.toJob :=
  (div_le_div_iff₀ a.cost b.cost).mp h

private theorem offer_flow {k : ℕ} (hk : k ≤ d.n) :
    ∃ e, d.Flow k 0 e [] ∧ Sorted e ∧
      ∀ i, k ≤ i → i < d.n → ∀ a ∈ e, Before (d.job i).toJob a.job := by
  induction k with
  | zero => exact ⟨[], .nil _, List.Pairwise.nil, by simp⟩
  | succ k ih =>
    obtain ⟨e, hf, hs, hb⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨.left (d.offer k hk) :: e, .left hk hf,
      List.Pairwise.cons (hb k le_rfl hk) hs, fun i hki hi a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact before_of_rank (d.ranked k i hki hi)
    · exact hb i (Nat.le_of_succ_le hki) hi a ha

private theorem flow_append {k t l : ℕ} {e f : List Event} {u v : List (Block A)}
    (he : d.Flow k t e u) (hf : d.Flow t l f v) :
    d.Flow k l (e ++ f) (u ++ v) := by
  induction he with
  | nil => exact hf
  | pend a _ ih => exact .pend a (ih hf)
  | left h _ ih => exact .left h (ih hf)

private theorem flow_split {k l : ℕ} {u : List (Block A)} (e f : List Event)
    (h : d.Flow k l (e ++ f) u) :
    ∃ t v w, u = v ++ w ∧ d.Flow k t e v ∧ d.Flow t l f w := by
  induction e generalizing k u with
  | nil => exact ⟨k, [], u, rfl, .nil _, h⟩
  | cons a e ih =>
    rw [List.cons_append] at h
    cases h with
    | pend b hf =>
      obtain ⟨t, v, w, rfl, hv, hw⟩ := ih hf
      exact ⟨t, b :: v, w, rfl, .pend b hv, hw⟩
    | left h hf =>
      obtain ⟨t, v, w, rfl, hv, hw⟩ := ih hf
      exact ⟨t, v, w, rfl, .left h hv, hw⟩

private theorem cut_pending {k l : ℕ} {e : List Event} {u : List (Block A)}
    (x : Job) (hf : d.Flow k l e u) (hs : Sorted e) :
    ∃ t p q v w, e = p ++ q ∧ u = v ++ w ∧ d.Flow k t p v ∧ d.Flow t l q w ∧
      Sorted (p ++ .pend x :: q) := by
  suffices ∃ p q, e = p ++ q ∧ Sorted (p ++ .pend x :: q) by
    obtain ⟨p, q, rfl, h⟩ := this
    obtain ⟨t, v, w, hu, hp, hq⟩ := d.flow_split p q hf
    exact ⟨t, p, q, v, w, rfl, hu, hp, hq, h⟩
  classical
  let r := fun a b : Event => Before a.job b.job
  let : Std.Total r :=
    ⟨fun a b => le_total ((a.job.t - 1) * b.job.c) ((b.job.t - 1) * a.job.c)⟩
  let : IsTrans Event r := ⟨fun _ _ _ h g => Before.trans h g⟩
  have h := List.Pairwise.orderedInsert (r := r) (.pend x) e hs
  rw [List.orderedInsert_eq_take_drop] at h
  exact ⟨_, _, List.takeWhile_append_dropWhile.symm, h⟩

/-- A rank-ordered trace of all left offers and exactly the given pending blocks. -/
theorem scan_flow (u : List (Block A)) :
    ∃ e v, d.Flow d.n 0 e v ∧ Sorted e ∧ v.Perm u := by
  induction u with
  | nil =>
    obtain ⟨e, hf, hs, _⟩ := d.offer_flow le_rfl
    exact ⟨e, [], hf, hs, .refl _⟩
  | cons a u ih =>
    obtain ⟨_, _, hf, hs, hv⟩ := ih
    obtain ⟨_, p, q, v, w, rfl, rfl, hp, hq, hs⟩ := d.cut_pending a.toJob hf hs
    exact ⟨_, _, d.flow_append hp (.pend a hq), hs,
      List.perm_middle.trans (hv.cons a)⟩

private theorem sorted_both {e m l : List Event} {j i : Event}
    (hj : Sorted (e ++ j :: (m ++ l))) (hi : Sorted (m ++ i :: l))
    (hji : Before j.job i.job) : Sorted (e ++ j :: (m ++ i :: l)) := by
  obtain ⟨he, ht, hpre⟩ := List.pairwise_append.mp hj
  refine List.pairwise_append.mpr ⟨he, List.pairwise_cons.mpr ⟨?_, hi⟩, ?_⟩
  · obtain ⟨hm, hl⟩ := List.forall_mem_append.mp (List.pairwise_cons.mp ht).1
    exact List.forall_mem_append.mpr ⟨hm, List.forall_mem_cons.mpr ⟨hji, hl⟩⟩
  · intro a ha
    obtain ⟨haj, hrest⟩ := List.forall_mem_cons.mp (hpre a ha)
    obtain ⟨hm, hl⟩ := List.forall_mem_append.mp hrest
    exact List.forall_mem_cons.mpr ⟨haj, List.forall_mem_append.mpr
      ⟨hm, List.forall_mem_cons.mpr ⟨Before.trans haj hji, hl⟩⟩⟩

private theorem rising_of_sorted {a : Event} {l : List Event} (h : Sorted (a :: l)) :
    Rising a.job l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    exact ⟨List.rel_of_pairwise_cons h List.mem_cons_self, ih (List.pairwise_cons.mp h).2⟩

private theorem rising_parts {j i : Job} {m l : List Event}
    (h : Rising j (m ++ .pend i :: l)) :
    Rising j m ∧ Before (lastJob j m) i ∧ Rising i l := by
  induction m generalizing j with
  | nil => exact ⟨trivial, h⟩
  | cons a m ih =>
    obtain ⟨hm, hb, hl⟩ := ih (j := a.job) h.2
    exact ⟨⟨h.1, hm⟩, hb, hl⟩

/-- The lower pivot is shared. Only the deferred setting inserts the higher
pivot, and it does so strictly in the suffix, even at a rank tie. -/
theorem scan_plan (u : List (Block A)) (i j : Block A) (hi : 1 ≤ i.t) (hj : 1 ≤ j.t)
    (hji : rank j ≤ rank i) (m q c : ℚ) (hm : 0 < m) (hq : 0 ≤ q) :
    ∃ p : Plan, p.i = i.toJob ∧ p.j = j.toJob ∧ p.m = m ∧ p.q = q ∧ p.preBase = c ∧
      ∀ b : Bool, ∃ k v w, d.Flow d.n k p.early v ∧ d.Flow k 0 (p.tail b) w ∧
        Sorted (p.early ++ .pend j.toJob :: p.tail b) ∧
        (v ++ w).Perm (if b then u else i :: u) := by
  obtain ⟨_, _, hf, hs, hv⟩ := d.scan_flow u
  obtain ⟨_, early, rest, v, _, rfl, rfl, he, ht, hlow⟩ := d.cut_pending j.toJob hf hs
  have hrest : Sorted rest := (List.pairwise_cons.mp (List.pairwise_append.mp hlow).2.1).2
  obtain ⟨_, mid, late, _, _, rfl, rfl, hmid, hlate, hhigh⟩ := d.cut_pending i.toJob ht hrest
  have hboth := sorted_both hlow hhigh (before_of_rank hji)
  obtain ⟨ho, htail, hpre⟩ := List.pairwise_append.mp hboth
  obtain ⟨hbetween, hup, hl⟩ := rising_parts (rising_of_sorted htail)
  refine ⟨⟨i.toJob, j.toJob, hi, hj, m, hm, q, hq, c, early, mid, late, ho,
    fun a ha => hpre a ha _ List.mem_cons_self, hbetween, hup, hl⟩,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro b
  cases b
  · refine ⟨_, _, _, he, d.flow_append hmid (.pend i hlate), hboth, ?_⟩
    exact (List.perm_middle.append_left v).trans (List.perm_middle.trans (hv.cons i))
  · exact ⟨_, _, _, he, d.flow_append hmid hlate, hlow, hv⟩

end JoinOrder.H2.Cutoff.Arm

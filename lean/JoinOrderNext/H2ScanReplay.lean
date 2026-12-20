import JoinOrderNext.H2ScanDefs
import JoinOrderNext.H2FlatLaws

/-! # Physical replay of an enabled selection script

The cursor `k` separates processed arm jobs (indices at least `k`) from future
offers. A script needs no optimality property: selected jobs extend an ideal,
and each deferred job is appended to the physical pending schedule. -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset
open scoped Classical
noncomputable section
variable {A : Type*}

variable {d : Arm A} {k l : ℕ} {u w : List (Block A)} {g : Block A}
  {z : State} {v x : Tangent} {e : List Event}

private def waiting (d : Arm A) (M : Mask) (k : ℕ) :=
  (d.tape.filter (d.active (range d.n) k)).filter (d.deferred M)

private theorem full_tape (d : Arm A) :
    d.tape.filter (d.active (range d.n) 0) = d.tape := by
  apply List.filter_eq_self.mpr
  rintro (a | b) m
  · rfl
  · simp [active, retain, (d.job_at m).1]

private theorem initial_tape (d : Arm A) :
    d.tape.filter (d.active (range d.n) d.n) = d.tape.filter (d.active ∅ 0) := by
  apply List.filter_congr
  rintro (a | b) m
  · rfl
  · simp [active, retain, not_le.mpr (d.job_at m).1]

private theorem skip_waiting (hk : k < d.n) (nz : k ∉ z.chosen)
    (hw : Schedule (waiting d z.chosen (k+1) ++ u.map Step.free) w) :
    Schedule (waiting d z.chosen k ++ u.map Step.free) (w ++ [d.job k]) := by
  obtain ⟨inc, exc⟩ := d.active_split hk (mem_range.mpr hk)
  simp only [waiting, inc, exc, List.filter_append, List.filter_cons, List.append_assoc,
    ite_eq_left (show d.deferred z.chosen (.free (d.job k)) = true by
      simp [deferred, d.label k hk, nz]), List.cons_append] at hw ⊢
  exact hw.release_last _

private theorem wait_insert (hk : k < d.n) (M : Mask) :
    waiting d (insert k M) k = waiting d M (k+1) := by
  obtain ⟨inc, exc⟩ := d.active_split hk (mem_range.mpr hk)
  have omitJob : d.deferred (insert k M) (.free (d.job k)) = false := by
    simp [deferred, d.label k hk]
  unfold waiting
  rw [inc, List.filter_append, List.filter_cons, omitJob, ite_eq_right (by decide : ¬ false = true),
    ← List.filter_append, ← exc]
  apply List.filter_congr
  rintro (a | b) m
  · rfl
  · have h := (List.mem_filter.mp m).2
    simp only [active, retain, decide_eq_true_eq] at h
    simp [deferred, show d.id b ≠ k by omega]

private theorem insert_after (d : Arm A) (M : Mask) (k : ℕ) :
    d.afterCharge (insert k M) (k+1) = d.afterCharge M (k+1) := by
  unfold afterCharge
  congr 2
  apply List.filter_congr
  rintro (a | b) _
  · rfl
  · by_cases eq : d.id b = k <;> simp [active, retain, eq]

private theorem job_mass (a : Block A) (p q : Tape A) :
    (run (p ++ .free a :: q)).T = a.t * (run (p ++ q)).T := by
  rw [run_append_T, run_append_T]
  have h : (run (.free a :: q)).T = a.t * (run q).T := (eval_put a (norm_ordered q)).1
  rw [h]; ring

private theorem select_after (hk : k < d.n) {M : Mask} (hm : d.data.Ideal M)
    (ready : d.needed k ⊆ M) :
    d.data.Ideal (insert k M) ∧
    (d.afterCharge (insert k M) k).T = (d.job k).t * (d.afterCharge M (k+1)).T ∧
    (d.afterCharge (insert k M) k).C = (d.job k).t * (d.afterCharge M (k+1)).C + d.offset k := by
  have hi : d.data.Ideal (insert k M) := by
    refine ⟨insert_subset (mem_range.mpr hk) hm.bound, ?_⟩
    intro i j m ij jn gap
    apply mem_insert_of_mem
    rcases mem_insert.mp m with rfl | m
    · exact ready (d.mem_needed.mpr ⟨ij, jn, gap⟩)
    · exact hm.force m ij jn gap
  refine ⟨hi, ?_, ?_⟩
  · obtain ⟨inc, exc⟩ := d.active_split hk (mem_insert_self k M)
    rw [← insert_after d M, afterCharge, afterCharge, inc, exc]
    exact job_mass ..
  · rw [d.price_shift hi (mem_insert_self k M), insert_after]

/-- The scan state has the price and mass of an actual script; `Q` may omit
a nonnegative fixed charge from the gate. -/
structure Paid (d : Arm A) (g : Block A) (k : ℕ) (u : List (Block A)) (z : State) : Prop where
  ideal : d.data.Ideal z.chosen
  lower : ∀ j ∈ z.chosen, k ≤ j
  base : (d.afterCharge z.chosen k).C ≤ z.C - z.Q
  price : ∃ w, Schedule (waiting d z.chosen k ++ u.map Step.free) w ∧
    z.T = (d.afterCharge z.chosen k * (affine g * eval w)).T ∧
    z.C = (d.afterCharge z.chosen k * (affine g * eval w)).C

theorem Paid.start (hs : z.chosen = ∅)
    (ht : z.T = (d.afterCharge ∅ 0).T * g.t)
    (hc : z.C = (d.afterCharge ∅ 0).C + (d.afterCharge ∅ 0).T * g.c)
    (hb : (d.afterCharge ∅ 0).C ≤ z.C - z.Q) : d.Paid g d.n [] z := by
  have hw : waiting d ∅ d.n = [] := by
    rw [waiting, initial_tape, List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    rintro (a | b) _ <;> simp [deferred, active, retain]
  constructor
  · rw [hs]
    exact ⟨empty_subset _, by simp⟩
  · simp [hs]
  · rwa [after_empty]
  · refine ⟨[], ?_, ?_, ?_⟩
    · rw [hs, hw]; exact .nil
    · rw [after_empty, show eval ([] : List (Block A)) = 1 from rfl, mul_one]
      exact ht
    · rw [after_empty, show eval ([] : List (Block A)) = 1 from rfl, mul_one]
      exact hc

private theorem Paid.select (h : d.Paid g (k+1) u z) (hk : k < d.n)
    (ready : d.needed k ⊆ z.chosen) : d.Paid g k u (pre (d.offer k hk) z) := by
  obtain ⟨ideal, mass, charge⟩ := select_after hk h.ideal ready
  refine ⟨ideal, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | m
    · exact le_rfl
    · exact le_trans (Nat.le_succ _) (h.lower _ m)
  · simp only [pre, offer, charge]
    linarith only [mul_le_mul_of_nonneg_left h.base (d.job k).pos.le]
  · obtain ⟨w, hw, ht, hc⟩ := h.price
    refine ⟨w, ?_, ?_, ?_⟩
    · simpa only [pre, offer, wait_insert hk] using hw
    · simp only [pre, offer, ht, AffOp.mul_T, mass]; ring
    · simp only [pre, offer, hc, AffOp.mul_C, charge, mass]; ring

private theorem Paid.defer {w' : List (Block A)} (h : d.Paid g k u z) (a : Block A)
    (hs : ∀ w, Schedule (waiting d z.chosen k ++ u.map Step.free) w →
      Schedule (waiting d z.chosen l ++ w'.map Step.free) (w ++ [a]))
    (he : d.afterCharge z.chosen l = d.afterCharge z.chosen k) (hle : l ≤ k) :
    d.Paid g l w' (post a.toJob z) := by
  refine ⟨h.ideal, fun j m => hle.trans (h.lower j m), ?_, ?_⟩
  · simp only [post, he]; linarith only [h.base]
  · obtain ⟨w, hw, ht, hc⟩ := h.price
    refine ⟨w ++ [a], hs w hw, ?_, ?_⟩ <;>
      simp only [post, ht, hc, he, eval_append, show eval [a] = affine a by simp [eval],
        AffOp.mul_T, AffOp.mul_C, affine] <;> ring

theorem Paid.pend (h : d.Paid g k u z) (a : Block A) :
    d.Paid g k (u ++ [a]) (post a.toJob z) := by
  refine h.defer a ?_ rfl le_rfl
  intro w hw
  have ha : Schedule [Step.free a] [a] := Schedule.free (l := []) (r := []) a .nil
  simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using hw.append ha

private theorem Paid.skip (h : d.Paid g (k+1) u z) (hk : k < d.n) :
    d.Paid g k u (post (d.job k).toJob z) := by
  have ne : k ∉ z.chosen := fun m => (Nat.not_succ_le_self _) (h.lower k m)
  exact h.defer _ (fun _ hw => skip_waiting hk ne hw) (d.active_skip ne) (Nat.le_succ _)

/-- Frozen choices give physical competitors at any setting with the same prior choices.
On the diagonal this also checks every visited offer. -/
theorem Flow.replay (h : d.Flow k l e w) (hv : d.Paid g k u v.state)
    (en : Enabled (record e x) v) :
    d.Paid g l (u ++ w) (play (record e x) v).state ∧ (v = x → Checks e v) := by
  induction h generalizing x v u with
  | nil => simpa only [List.append_nil, record, play, Checks, implies_true, and_true]
  | @pend k l e w a _ ih =>
    obtain ⟨next, checks⟩ := ih (x := advance a.toJob x) (v := advance a.toJob v)
      (hv.pend a) en.2
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc] at next
      exact next
    · rintro rfl; exact ⟨trivial, checks rfl⟩
  | @left k l e w hk _ ih =>
    let f := (Event.left (d.offer k hk)).freeze x
    have hn : d.Paid g k u (f.run v).state := by
      have enabled : f.enabled v.state := en.1
      simp only [f, Event.freeze] at enabled ⊢
      by_cases take : Take (d.offer k hk) x.state <;> simp only [take, ite_true, ite_false] at enabled ⊢
      · exact hv.select hk enabled
      · exact hv.skip hk
    obtain ⟨next, checks⟩ := ih (x := (Event.left (d.offer k hk)).run x) (v := f.run v)
      hn en.2
    refine ⟨next, ?_⟩
    rintro rfl
    refine ⟨d.offer_proper hk _ hv.base, ?_⟩
    simpa only [f, Event.freeze_run] using checks (Event.freeze_run _ _)

theorem Flow.checks (h : d.Flow k l e w) (hv : d.Paid g k u v.state) :
    d.Paid g l (u ++ w) (scan e v).state ∧ Checks e v := by
  obtain ⟨next, checks⟩ := h.replay (x := v) hv (enabled_record _ rfl)
  rw [play_record] at next
  exact ⟨next, checks rfl⟩

theorem Paid.via_le (h : d.Paid g 0 u z) : d.via g (u.map Step.free) z.chosen ≤ z.C := by
  obtain ⟨w, hw, _, hc⟩ := h.price
  rw [waiting, full_tape] at hw
  rw [via, hc]
  simp only [AffOp.mul_C]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (eval_mass_pos _).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw.charge g.pos.le)

theorem scan_zero (d : Arm A) (g : Block A) (u : List (Block A)) :
    d.scanEval 0 g u = run (d.gateTape g (u.map Step.free)) := by
  rw [scanEval, full_tape]; rfl

theorem scan_start (d : Arm A) (g : Block A) :
    d.scanEval d.n g [] = d.afterCharge ∅ 0 * affine g := by
  have h : Light (rank g) (d.tape.filter (d.active ∅ 0)) := by
    rintro (a | b) m
    · trivial
    · simp [active, retain] at m
  have hi : High (rank g) (norm [Step.path g]) := by simp [High, Step.act, pool]
  rw [scanEval, initial_tape, run, List.map_nil, (append_barrier h hi).2]
  simp [afterCharge, Step.act, pool, show eval ([] : List (Block A)) = 1 from rfl]

private theorem change_pending (p : Tape A) {u v w : List (Block A)} (perm : u.Perm v)
    (h : Schedule (p ++ u.map Step.free) w) : Schedule (p ++ v.map Step.free) w := by
  induction p generalizing w with
  | nil => exact schedule_free_iff.mpr ((schedule_free_iff.mp h).trans perm)
  | cons e p ih =>
    rw [List.cons_append] at h ⊢
    cases h with
    | path a h => exact .path a (ih h)
    | free a h => exact .free a (ih h)

private theorem run_perm (p : Tape A) {u v : List (Block A)} (perm : u.Perm v) :
    run (p ++ u.map Step.free) = run (p ++ v.map Step.free) := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable (p ++ u.map Step.free)
  obtain ⟨y, hy, _, ey⟩ := norm_realizable (p ++ v.map Step.free)
  have h := change_pending p perm hx
  have h' := change_pending p perm.symm hy
  apply AffOp.ext
  · exact (congrArg AffOp.T ex.symm).trans h.multiplier.symm
  · exact le_antisymm (h'.charge.trans_eq (congrArg AffOp.C ey))
      (h.charge.trans_eq (congrArg AffOp.C ex))

theorem post_perm (d : Arm A) (M : Mask) {u v : List (Block A)} (perm : u.Perm v) :
    run (d.postTape M (u.map Step.free)) = run (d.postTape M (v.map Step.free)) := by
  exact run_perm _ perm

/-- The gate depends on the multiset of pending jobs, not on their enumeration. -/
theorem gate_perm (d : Arm A) (g : Block A) {u v : List (Block A)} (perm : u.Perm v) :
    run (d.gateTape g (u.map Step.free)) = run (d.gateTape g (v.map Step.free)) := by
  have h := run_perm (d.tape ++ [.path g]) perm
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h
  exact h

end
end JoinOrder.H2.Cutoff.Arm

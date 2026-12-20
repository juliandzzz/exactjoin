import JoinOrderNext.H2ScanDefs

/-! # Eligibility of strict offers on a projected arm

A strictly cheaper insertion exposes a suffix at or beyond its effective gap
whose normalized blocks all have strictly higher rank. Every required job
was released before this suffix. Removing intervening jobs preserves the
barrier, so an earlier scan could not place a required job last, even on a tie.
-/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset
noncomputable section
variable {A : Type*} (d : Arm A)

/-- Consecutive scans differ just by the release of job `i`. -/
theorem scan_split {i : ℕ} (hi : i < d.n) (g : Block A) (u : List (Block A)) :
    let P := (d.prior i).filter (d.lower i)
    let T := (d.later i).filter (d.lower i) ++ .path g :: u.map Step.free
    d.scanEval i g u = run (P ++ .free (d.job i) :: T) ∧
    d.scanEval (i+1) g u = run (P ++ T) := by
  have lower_eq {s : Tape A} (hs : s ⊆ d.tape) :
      s.filter (d.active (range d.n) (i+1)) = s.filter (d.lower i) := by
    apply List.filter_congr
    rintro (a | b) he
    · rfl
    · simp [active, lower, retain, (d.job_at (hs he)).1]
  obtain ⟨before, after⟩ := d.active_split hi (mem_range.mpr hi)
  dsimp only [scanEval]
  rw [before, after, lower_eq (s := d.prior i) (List.take_subset ..),
    lower_eq (s := d.later i) (List.drop_subset ..), List.append_assoc, List.cons_append,
    List.append_assoc]
  exact ⟨rfl, rfl⟩

variable {r : ℚ} {u v : List (Block A)} {s t : Tape A}

/-- With low pending jobs, the first pool that breaks the rank bound as
we scan outward yields a strictly high suffix containing the gate. -/
private theorem gate_suffix (g : Block A) (hu : Low r u) (hs : Light r s)
    (bad : ¬ Low r (norm (s ++ .path g :: u.map Step.free))) :
    ∃ p q, s = p ++ q ∧ Above r (norm (q ++ .path g :: u.map Step.free)) := by
  have barrier (a : Block A) {w : List (Block A)} (lo : Low r w)
      (h : ¬ Low r (pool a w)) : Above r (pool a w) := by
    rcases pool_split a lo (show Above r [] by simp [Above]) with h' | h'
    · exact (h h'.1).elim
    · simpa only [List.append_nil] using h'
  induction s with
  | nil =>
    have low : Low r (norm (u.map Step.free)) := by
      clear bad
      induction u with
      | nil => exact hu
      | cons a u ih => exact (ih hu.tail).put (hu a List.mem_cons_self)
    exact ⟨[], [], rfl, barrier g low bad⟩
  | cons e s ih =>
    by_cases low : Low r (norm (s ++ .path g :: u.map Step.free))
    · cases e with
      | free a => exact (bad (low.put (hs _ List.mem_cons_self))).elim
      | path a => exact ⟨[], _, rfl, barrier a low bad⟩
    obtain ⟨p, q, eq, high⟩ := ih hs.tail low
    exact ⟨e :: p, q, by rw [eq, List.cons_append], high⟩

private theorem norm_ne (hne : s ≠ []) : norm s ≠ [] := by
  obtain ⟨w, hw, h⟩ := norm_expansion s
  have ne : w ≠ [] := by
    cases hw with
    | nil => exact (hne rfl).elim
    | path => simp
    | free => simp
  intro he
  rw [he] at h
  cases h
  exact ne rfl

private theorem cross_strict (a : Block A) (ne : u ≠ []) (high : Above (rank a) u) :
    a.c + a.t * (eval u).C < (eval u).C + a.c * (eval u).T := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil ne
  clear ne
  induction w generalizing b with
  | nil =>
    have h := (div_lt_div_iff₀ a.cost b.cost).mp (high b List.mem_cons_self)
    rw [show eval [b] = affine b by simp [eval]]
    simp only [affine]
    linarith only [h]
  | cons c w ih =>
    have h := strict_fuse (high b List.mem_cons_self) (high.tail.high c List.mem_cons_self)
    rw [eval_cons, eval_cons, ← mul_assoc, ← affine_fuse]
    exact ih _ (high.tail.tail.cons h)

/-- Putting the released job immediately before the barrier beats appending it
at the end. Only the scan without the job needs to split optimally here. -/
private theorem strict_post (a : Block A) {P S R : Tape A}
    (light : Light (rank a) (P ++ S)) (hne : R ≠ []) (high : Above (rank a) (norm R)) :
    (run (P ++ .free a :: (S ++ R))).C <
      (run (P ++ (S ++ R))).C + a.c * (run (P ++ (S ++ R))).T := by
  obtain ⟨x, hx, _, ex⟩ := norm_realizable (P ++ S)
  obtain ⟨y, hy, _, ey⟩ := norm_realizable R
  have bound := ((hx.release_last a).append hy).charge
  rw [List.append_assoc, List.cons_append, eval_append, eval_append, ex, ey,
    show eval [a] = affine a by simp [eval]] at bound
  refine lt_of_le_of_lt bound ?_
  rw [run, ← List.append_assoc, (append_barrier light high.high).2]
  simp only [AffOp.mul_C, AffOp.mul_T, affine]
  linarith only [mul_lt_mul_of_pos_left (cross_strict a (norm_ne hne) high)
    (eval_mass_pos (norm (P ++ S)))]

/-- Nonnegative deletions preserve strictness, including at the zero cutoff:
use the actual first normalized rank as a strictly positive threshold. -/
private theorem delete_above (del : Deletes s t) (ne : s ≠ []) (hr : 0 ≤ r)
    (high : Above r (norm s)) : Above r (norm t) := by
  obtain ⟨b, w, eq⟩ := List.exists_cons_of_ne_nil (norm_ne ne)
  have ord := norm_ordered s
  rw [eq] at high ord
  have lt := high b List.mem_cons_self
  have h : High (rank b) (norm s) := by rw [eq]; exact ord.high.cons le_rfl
  exact fun a ha => lt.trans_le (del.high (hr.trans_lt lt) h a ha)

private theorem pending_deletes (hv : v <+: u) (hh : High 0 (u.drop v.length)) :
    Deletes (u.map Step.free) (v.map Step.free) := by
  obtain ⟨w, rfl⟩ := hv
  rw [List.drop_left] at hh
  have drop : Deletes (w.map Step.free) [] := by
    induction w with
    | nil => exact .nil
    | cons a w ih => exact .drop (hh a List.mem_cons_self) (ih hh.tail)
  rw [List.map_append]
  induction v with
  | nil => exact drop
  | cons a v ih => exact .keep _ ih

private theorem free_growth {b : Block A} (h : Step.free b ∈ d.tape) : 0 ≤ rank b := by
  obtain ⟨valid, eq⟩ := d.job_at h
  exact eq ▸ d.growth (d.id b) valid

private theorem lower_deletes {i j : ℕ} (hij : i < j) {p : Tape A}
    (hp : p ⊆ d.tape) (ht : Deletes s t) :
    Deletes (p.filter (d.lower i) ++ s) (p.filter (d.lower j) ++ t) := by
  induction p with
  | nil => exact ht
  | cons e p ih =>
    have del := ih (fun _ hm => hp (List.mem_cons_of_mem _ hm))
    cases e with
    | path a => exact .keep _ del
    | free b =>
      simp only [List.filter_cons, lower, retain, decide_eq_true_eq]
      by_cases hj : j < d.id b
      · rw [ite_eq_left (hij.trans hj), ite_eq_left hj]
        exact .keep _ del
      rw [ite_eq_right hj]
      split
      · exact .drop (d.free_growth (hp List.mem_cons_self)) del
      · exact del

/-- Locate the strict barrier on the original, unfiltered tape. -/
private theorem scan_barrier {i : ℕ} (hi : i < d.n) (g : Block A) (hu : Low (rank (d.job i)) u)
    (strict : (d.scanEval i g u).C <
      (d.scanEval (i+1) g u).C + (d.job i).c * (d.scanEval (i+1) g u).T) :
    ∃ k, d.gap i ≤ k ∧ Above (rank (d.job i))
      (norm ((d.tape.drop k).filter (d.lower i) ++ .path g :: u.map Step.free)) := by
  have light := d.lower_light i (show d.later i ⊆ d.tape from List.drop_subset ..)
  have bad : ¬ Low (rank (d.job i))
      (norm ((d.later i).filter (d.lower i) ++ .path g :: u.map Step.free)) := by
    intro lo
    have lp := d.lower_light i (show d.prior i ⊆ d.tape from List.take_subset ..)
    have hc := (insert_price (d.job i) lp lo (q := []) (by simp [High])).2
    simp only [List.append_nil] at hc
    obtain ⟨before, after⟩ := d.scan_split hi g u
    rw [before, after] at strict
    unfold run at strict
    linarith only [strict, hc]
  obtain ⟨p, q, eq, high⟩ := gate_suffix g hu light bad
  have sub : q ⊆ (d.later i).filter (d.lower i) := by rw [eq]; exact (List.suffix_append ..).subset
  have hq : High (rank (d.job i)) (norm q) := by
    apply high_prefix (d.growth i hi) _ high.high
    exact fun _ h => d.free_growth (List.drop_subset _ d.tape (List.mem_filter.mp (sub h)).1)
  obtain ⟨k, hk, _, back⟩ := d.lift_cut hi eq hq
  exact ⟨k, hk, by rwa [back]⟩

/-- A declined lower job rules out a strict pre offer at every release
that requires it. This includes equal ranks and post-last cost ties. -/
theorem scan_ready {i j : ℕ} (hi : i < d.n) (g : Block A) (u : List (Block A))
    (hu : Low (rank (d.job i)) u) (hj : j ∈ d.needed i) (h : d.declined j g u) :
    ¬ (d.scanEval i g u).C <
      (d.scanEval (i+1) g u).C + (d.job i).c * (d.scanEval (i+1) g u).T := by
  intro strict
  obtain ⟨hij, hjn, force⟩ := d.mem_needed.mp hj
  obtain ⟨v, hv, hh, post⟩ := h
  obtain ⟨k, hk, high⟩ := d.scan_barrier hi g hu strict
  have del := d.lower_deletes hij (List.drop_subset k d.tape) (Deletes.keep (.path g)
    (pending_deletes hv (fun b hb => (d.growth j hjn).trans (hh b hb))))
  have above := delete_above del (by simp) (d.growth i hi) high
  have barrier : Above (rank (d.job j))
      (norm ((d.tape.drop k).filter (d.lower j) ++ .path g :: v.map Step.free)) :=
    fun b hb => (d.ranked i j hij hjn).trans_lt (above b hb)
  have before : d.loc j < k := ((d.forced_iff hij hjn).mp force).trans_le hk
  let mid := (d.later j).take (k - (d.loc j + 1))
  have cut : d.later j = mid ++ d.tape.drop k := by
    have e := List.take_append_drop (k - (d.loc j + 1)) (d.later j)
    rw [later, List.drop_drop, Nat.add_sub_of_le before] at e
    exact e.symm
  have light : Light (rank (d.job j))
      ((d.prior j).filter (d.lower j) ++ mid.filter (d.lower j)) := by
    rw [← List.filter_append]
    apply d.lower_light
    exact List.append_subset.mpr ⟨List.take_subset ..,
      List.Subset.trans (List.take_subset _ (d.later j)) (List.drop_subset ..)⟩
  obtain ⟨insert, skip⟩ := d.scan_split hjn g v
  rw [insert, skip, cut, List.filter_append, List.append_assoc] at post
  exact (strict_post (d.job j) light (by simp) barrier).ne post

end
end JoinOrder.H2.Cutoff.Arm

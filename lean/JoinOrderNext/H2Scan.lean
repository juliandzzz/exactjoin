import JoinOrderNext.H2ScanRoute
import JoinOrderNext.H2TapeIndex

/-! # Unconditional projection of a two-arm stage

At each right-hand square, remove the two pivot jobs from the pending tape
and merge all other pending jobs with the left offers. A single projected plan
serves both high settings and every interpolation of the lower job. The right
prepayment stays outside the gate and outside the normalized oracle. -/

namespace JoinOrder.H2
open Chain Spine Cutoff JoinOrder.H2.Positive Projected Finset
open scoped Classical
noncomputable section
variable {V : Type*}

namespace Cutoff.Arm

/-- Moving a right release into the mask takes out exactly one pending
occurrence and scales the throughput, with no restriction on the other bits. -/
private theorem switch (d : Arm V) {M : Mask} {i : ℕ} (hi : i < d.n) (ni : i ∉ M) :
    (d.afterCharge (insert i M) 0).T = (d.job i).t * (d.afterCharge M 0).T ∧
    (d.job i :: d.rest (insert i M)).Perm (d.rest M) := by
  have h := d.atJob i hi
  change d.tape = d.prior i ++ .free (d.job i) :: d.later i at h
  have len : (d.prior i).length = d.loc i := by simp [prior, min_eq_left (d.loc_lt hi).le]
  have same (s : Tape V) (hne : ∀ b, Step.free b ∈ s → d.id b ≠ i) :
      s.filter (d.deferred (insert i M)) = s.filter (d.deferred M) := by
    apply List.filter_congr
    rintro (a | b) m
    · rfl
    · simp [deferred, hne _ m]
  have left := same (d.prior i) (by
    intro b m eq
    obtain ⟨l, r, e⟩ := List.mem_iff_append.mp m
    rw [e, List.append_assoc, List.cons_append] at h
    have pos := (d.occurs _ _ _ h).2.1
    rw [eq] at pos
    rw [e, List.length_append, List.length_cons] at len
    omega)
  have right := same (d.later i) (by
    intro b m eq
    obtain ⟨l, r, e⟩ := List.mem_iff_append.mp m
    have tape : d.tape = (d.prior i ++ .free (d.job i) :: l) ++ .free b :: r := by
      rw [h, e, List.append_assoc, List.cons_append]
    have pos := (d.occurs _ _ _ tape).2.1
    rw [eq, List.length_append, List.length_cons, len] at pos
    omega)
  have perm : (d.job i :: d.rest (insert i M)).Perm (d.rest M) := by
    simp only [rest, h, List.filter_append, left, right, List.filter_cons, deferred,
      d.label i hi, mem_insert, true_or, not_true_eq_false, ni, not_false_eq_true,
      decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true, List.map_append,
      List.map_cons, Step.block]
    exact List.perm_middle.symm
  refine ⟨?_, perm⟩
  have mass := (d.divide (insert i M)).mass.symm.trans (d.divide M).mass
  rw [← run_free_perm perm, List.map_cons] at mass
  have t := (eval_put (d.job i) (norm_ordered ((d.rest (insert i M)).map Step.free))).1
  change (run (.free (d.job i) :: (d.rest (insert i M)).map Step.free)).T =
    (d.job i).t * (run ((d.rest (insert i M)).map Step.free)).T at t
  rw [t, mul_left_comm, ← mul_assoc] at mass
  exact mul_right_cancel₀ (run_pos _).ne' mass

end Cutoff.Arm

namespace Stage

private def waiting (b : Stage V) (M : Mask) := b.right.rest M ++ b.fixed

private theorem waiting_eq (b : Stage V) (M : Mask) :
    (b.waiting M).map Step.free = b.tailTape M := by
  rw [waiting, List.map_append, Arm.rest_eq]; rfl

private theorem waiting_perm (b : Stage V) {M : Mask} {i : ℕ} (hi : i < b.right.n) (ni : i ∉ M) :
    (b.right.job i :: b.waiting (insert i M)).Perm (b.waiting M) :=
  (b.right.switch hi ni).2.append_right _

private def adjusted (b : Stage V) (p : b.Pick) (M : Mask) {j : Job} (x : Setting j) : Block V where
  t := (b.right.afterCharge M 0).T * x.factor * Envelope.mass b.seed b.neg
  c := p.val.lin false + (b.right.afterCharge M 0).T * x.factor * p.val.mix
  word := []
  pos := mul_pos (mul_pos (eval_mass_pos _) x.pos) (Envelope.mass_pos _ _)
  cost := by
    obtain ⟨lin, mix⟩ := Envelope.full_signs b.seed b.neg b.base b.shift
      (Envelope.envelope_subset _ _ p.property)
    exact add_pos_of_nonneg_of_pos (lin false) (mul_pos (mul_pos (eval_mass_pos _) x.pos) mix)

/-- At fixed high bit, the mask `M` has the low bit off. Compare all
settings by physical replay and identify both endpoints by reinserting
the low job, either entirely after the gate or entirely before it. -/
private theorem side (b : Stage V) (p : b.Pick) (q : Plan) (high : Bool) (M : Mask)
    {j : ℕ} (hj : j < b.right.n) (nj : j ∉ M) (low : q.j = (b.right.job j).toJob)
    (route : b.left.Route q high (b.waiting (insert j M)))
    (mass : q.mass high = (b.left.afterCharge ∅ 0).T * (b.right.afterCharge M 0).T *
      Envelope.mass b.seed b.neg)
    (cost : q.gateCost high = (b.left.afterCharge ∅ 0).T * (b.right.afterCharge M 0).T * p.val.mix)
    (base : q.preBase = (b.left.afterCharge ∅ 0).C + (b.left.afterCharge ∅ 0).T * p.val.lin false) :
    (∀ x, q.Valid high x) ∧
    (∀ x y, (q.finish high y).state.C ≤ (q.replay high x y).state.C) ∧
    q.price high 0 = b.oracle p M ∧ q.price high 1 = b.oracle p (insert j M) := by
  obtain ⟨lin, _⟩ := Envelope.full_signs b.seed b.neg b.base b.shift
    (Envelope.envelope_subset _ _ p.property)
  have scan (x : Setting q.j) := route.run_plan x (b.right.job j).word (b.adjusted p M x)
    (by simp only [Plan.start, mass, adjusted]; ring)
    (by simp only [Plan.start, cost, base, adjusted]; ring)
    (by
      simp only [Plan.start, base, add_sub_cancel_right]
      exact le_add_of_nonneg_right (mul_nonneg (eval_mass_pos _).le (lin false)))
  refine ⟨fun x => (scan x).1, fun x y => (scan y).2.1 x, ?_, ?_⟩
  · let x : Setting q.j := ⟨0, le_rfl, zero_le_one, q.low_growth⟩
    have h := (scan x).2.2
    have fac : x.factor = 1 := by simp [Setting.factor, x]
    have gateEq : b.adjusted p M x = b.gate p M := by simp [adjusted, gate, fac]
    rw [Arm.residue_zero _ low x rfl, List.singleton_append, gateEq,
      b.left.gate_perm _ (b.waiting_perm hj nj), waiting_eq] at h
    exact (q.price_at high x).trans h
  · let x : Setting q.j := ⟨1, zero_le_one, le_rfl, q.low_growth⟩
    have h := (scan x).2.2
    have fac : x.factor = (b.right.job j).t := by simp [Setting.factor, x, low]
    have gateEq : b.adjusted p M x = b.gate p (insert j M) := by
      simp only [adjusted, gate, fac, (b.right.switch hj nj).1,
        mul_comm (b.right.job j).t (b.right.afterCharge M 0).T]
    rw [Arm.residue_one _ x rfl, List.nil_append, gateEq, waiting_eq] at h
    exact (q.price_at high x).trans h

/-- Every pair of arms, including non-chain right ideals, has a common
greedy event trace for each projected square. -/
theorem projects (b : Stage V) : b.Projects := by
  intro p M i j hij ni nj _ _ _ hijM
  have hi : i < b.right.n := mem_range.mp (hijM.bound (mem_insert_self _ _))
  have hj : j < b.right.n := mem_range.mp (hijM.bound (mem_insert_of_mem (mem_insert_self _ _)))
  let W := b.left.afterCharge ∅ 0
  let Y := (b.right.afterCharge M 0).T
  have xy : 0 < W.T * Y := mul_pos (eval_mass_pos _) (eval_mass_pos _)
  obtain ⟨_, mix⟩ := Envelope.full_signs b.seed b.neg b.base b.shift
    (Envelope.envelope_subset _ _ p.property)
  obtain ⟨q, high, low, mass, cost, base, flow⟩ :=
    b.left.scan_plan (b.waiting (insert i (insert j M))) (b.right.job i) (b.right.job j)
      (b.right.job_growth hi) (b.right.job_growth hj) (b.right.ranked _ _ hij hj)
      (W.T * Y * Envelope.mass b.seed b.neg) (W.T * Y * p.val.mix)
      (W.C + W.T * p.val.lin false) (mul_pos xy (Envelope.mass_pos _ _)) (mul_pos xy mix).le
  have lo : b.left.Route q false (b.waiting (insert j M)) := by
    obtain ⟨k, v, w, early, late, ord, perm⟩ := flow false
    refine ⟨k, v, w, early, late, by rw [low]; exact ord, ?_⟩
    exact perm.trans (b.waiting_perm hi (by simp [hij.ne, ni]))
  have up : b.left.Route q true (b.waiting (insert j (insert i M))) := by
    obtain ⟨k, v, w, early, late, ord, perm⟩ := flow true
    refine ⟨k, v, w, early, late, by rw [low]; exact ord, ?_⟩
    rw [insert_comm]; exact perm
  obtain ⟨c₀, a₀, e₀, l₀⟩ := b.side p q false M hj nj low lo mass cost base
  obtain ⟨c₁, a₁, e₁, l₁⟩ := b.side p q true (insert i M) hj (by simp [hij.ne', nj]) low up
    (by simp only [Plan.mass, ite_true, high, mass, (b.right.switch hi ni).1, W, Y]; ring)
    (by simp only [Plan.gateCost, ite_true, high, cost, (b.right.switch hi ni).1, W, Y]; ring) base
  rw [insert_comm] at l₁
  refine ⟨q, congrArg Job.t high, congrArg Job.t low, ⟨?_, ?_⟩, e₀, l₀, e₁, l₁⟩
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption

end Stage
end
end JoinOrder.H2

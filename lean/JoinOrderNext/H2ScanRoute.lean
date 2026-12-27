import JoinOrderNext.H2ScanGreedy

/-! # Continuous lower setting and the physical Plan trace

For every setting below one, the deferred residual is a positive block of the
same rank as the lower job. At one it disappears. The greedy scan and every
frozen replay use the same residual, without a zero-cost block. -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset
open scoped Classical
noncomputable section
variable {A : Type*}

variable {j : Job} {d : Arm A} {k : ℕ} {u : List (Block A)} {g : Block A} {z : State}

private def restJob (x : Setting j) (h : x.θ < 1) : Job where
  t := j.t / x.factor
  c := (1 - x.θ) * j.c / x.factor
  pos := div_pos j.pos x.pos
  cost := div_pos (mul_pos (sub_pos.mpr h) j.cost) x.pos

private theorem rest_level (x : Setting j) (h : x.θ < 1) :
    level (restJob x h) = level j := by
  apply (div_eq_div_iff (restJob x h).cost.ne' j.cost.ne').mpr
  simp only [restJob]
  have pos := x.pos.ne'
  field_simp
  unfold Setting.factor; ring

private theorem residual_eq (x : Setting j) (h : x.θ < 1) (z : State) :
    (residual x z).state = post (restJob x h) z := by
  simp only [residual, post, restJob]
  congr 1 <;> ring

private theorem residual_done (x : Setting j) (h : x.θ = 1) (z : State) :
    (residual x z).state = z := by
  have factor : x.factor = j.t := by simp [Setting.factor, h]
  have pos := j.pos.ne'
  simp [residual, h, factor, mul_div_cancel_left₀ _ pos]

def residue (word : List A) (x : Setting j) : List (Block A) :=
  if h : x.θ < 1 then [⟨restJob x h, word⟩] else []

theorem residue_zero (a : Block A) (ha : j = a.toJob) (x : Setting j) (h : x.θ = 0) :
    residue a.word x = [a] := by
  subst j
  have lt : x.θ < 1 := h.trans_lt zero_lt_one
  rw [residue, dite_eq_left lt]
  simp [restJob, Setting.factor, h]

theorem residue_one (word : List A) (x : Setting j) (h : x.θ = 1) : residue word x = [] := by
  simp [residue, h]

private theorem Past.residue {r : ℚ} (h : d.Past k u r) (word : List A) (x : Setting j)
    (hj : level j ≤ r) : d.Past k (u ++ residue word x) r := by
  rw [Arm.residue]
  split
  · rename_i lt
    exact h.pend ((rest_level x lt).le.trans hj)
  · rwa [List.append_nil]

private theorem Paid.residual (h : d.Paid g k u z) (word : List A) (x : Setting j) :
    d.Paid g k (u ++ residue word x) (residual x z).state := by
  rw [residue]
  split
  · rename_i lt
    rw [residual_eq x lt]
    exact h.pend _
  · rename_i nlt
    rwa [List.append_nil, residual_done x (le_antisymm x.hi (not_lt.mp nlt))]

private theorem Ahead.residual (h : d.Ahead g k u z) (word : List A) (x : Setting j)
    (hist : d.Past k u (level j)) :
    d.Ahead g k (u ++ residue word x) (residual x z).state := by
  rw [residue]
  split
  · rename_i lt
    rw [residual_eq x lt]
    exact h.pend _ (by change d.Past k u (level (restJob x lt)); rwa [rest_level])
  · rename_i nlt
    rwa [List.append_nil, residual_done x (le_antisymm x.hi (not_lt.mp nlt))]

/-- One high-bit setting of the merged plan, with the low pivot removed. -/
def Route (d : Arm A) (p : Plan) (b : Bool) (u : List (Block A)) : Prop :=
  ∃ k v w, d.Flow d.n k p.early v ∧ d.Flow k 0 (p.tail b) w ∧
    Sorted (p.early ++ .pend p.j :: p.tail b) ∧ (v ++ w).Perm u

/-- Simultaneous physical realization, offer checks and comparison with all
frozen scripts. The gate can vary with the setting. -/
theorem Route.run_plan {p : Plan} {b : Bool} (route : d.Route p b u) (x : Setting p.j)
    (word : List A) (g : Block A)
    (ht : (p.start b x).state.T = (d.afterCharge ∅ 0).T * g.t)
    (hc : (p.start b x).state.C = (d.afterCharge ∅ 0).C + (d.afterCharge ∅ 0).T * g.c)
    (hb : (d.afterCharge ∅ 0).C ≤ (p.start b x).state.C - (p.start b x).state.Q) :
    p.Valid b x ∧ (∀ y, (p.finish b x).state.C ≤ (p.replay b y x).state.C) ∧
    (p.finish b x).state.C = (run (d.gateTape g ((residue word x ++ u).map Step.free))).C := by
  obtain ⟨k, v, w, early, late, sorted, perm⟩ := route
  have paid : d.Paid g d.n [] (p.start b x).state := Paid.start rfl ht hc hb
  have ahead : d.Ahead g d.n [] (p.start b x).state := Ahead.start ht hc
  obtain ⟨pe, ce⟩ := early.checks paid
  obtain ⟨ae, past⟩ := early.ahead ahead (.pend p.j :: p.tail b) sorted (fun _ _ => Past.start ..)
  obtain ⟨first, order⟩ := List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1
  have pa : d.Paid g k (([] ++ v) ++ residue word x) (p.enter b x).state := pe.residual word x
  have aa : d.Ahead g k (([] ++ v) ++ residue word x) (p.enter b x).state :=
    ae.residual word x (past (.pend p.j) List.mem_cons_self)
  obtain ⟨pf, cf⟩ := late.checks pa
  have af := (late.ahead aa [] (by simpa only [List.append_nil, Sorted] using order) (by
    rw [List.append_nil]
    intro a ha
    exact (past a (List.mem_cons_of_mem _ ha)).residue word x (level_le (first a ha)))).1
  have eq := af.exact_cost pf
  refine ⟨⟨ce, cf⟩, ?_, ?_⟩
  · intro y
    obtain ⟨earlyOn, lateOn⟩ := p.replay_enabled b y x
    have prelude := (early.replay (x := p.start b y) paid earlyOn).1
    have re : d.Paid g k (([] ++ v) ++ residue word x) (p.reenter b y x).state :=
      prelude.residual word x
    have replay := (late.replay (x := p.enter b y) re lateOn).1
    exact eq.le.trans replay.gate_le
  · have pivot : (([] ++ v) ++ residue word x ++ w).Perm (residue word x ++ u) := by
      rw [List.nil_append]
      refine (List.perm_append_comm.append_right w).trans ?_
      rw [List.append_assoc]
      exact perm.append_left _
    exact eq.trans (congrArg AffOp.C (d.gate_perm g pivot))

end
end JoinOrder.H2.Cutoff.Arm

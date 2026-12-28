import JoinOrderNext.H2ScanReplay
import JoinOrderNext.H2ScanEligible
import JoinOrderNext.H2ScanMerge

/-! # Optimality along a merged projected scan

Maintain the one-sided bound `C ≤ normalized price` along with all declined
offers. This direction suffices because the strict branch of the physical
alternative can only become more attractive at a smaller charge. At the final
cursor the reverse bound follows independently from physical replay. -/

namespace JoinOrder.H2.Cutoff.Arm
open Chain Spine JoinOrder.H2.Positive Projected Finset
open scoped Classical
noncomputable section
variable {A : Type*}

variable {d : Arm A} {k l : ℕ} {u w : List (Block A)} {g : Block A}
  {z : State} {v : Tangent} {e : List Event}

def level (j : Job) := (j.t - 1) / j.c

theorem level_le {i j : Job} (h : Before i j) : level i ≤ level j :=
  (div_le_div_iff₀ i.cost j.cost).mpr h

/-- All releases and pending events seen so far are light at `r`. -/
def Past (d : Arm A) (k : ℕ) (u : List (Block A)) (r : ℚ) : Prop :=
  Low r u ∧ ∀ j, k ≤ j → j < d.n → rank (d.job j) ≤ r

theorem Past.start (d : Arm A) (r : ℚ) : d.Past d.n [] r :=
  ⟨by simp [Low], fun _ h h' => (h'.not_ge h).elim⟩

theorem Past.pend {r : ℚ} (h : d.Past k u r) {a : Block A} (ha : rank a ≤ r) :
    d.Past k (u ++ [a]) r := by
  refine ⟨?_, h.2⟩
  intro b m
  rcases List.mem_append.mp m with m | m
  · exact h.1 _ m
  · rwa [List.mem_singleton.mp m]

private theorem Past.left {r : ℚ} (h : d.Past (k+1) u r) (ha : rank (d.job k) ≤ r) :
    d.Past k u r := by
  refine ⟨h.1, ?_⟩
  intro j hj hjn
  rcases hj.eq_or_lt with rfl | lt
  · exact ha
  · exact h.2 j lt hjn

private theorem append_pending (a : Block A) (hist : d.Past k u (rank a)) :
    d.scanEval k g (u ++ [a]) = d.scanEval k g u * affine a := by
  have light : Light (rank a)
      (d.tape.filter (d.active (range d.n) k) ++ .path g :: u.map Step.free) := by
    intro e m
    rcases List.mem_append.mp m with m | m
    · cases e with
      | path => trivial
      | free b =>
        obtain ⟨mem, act⟩ := List.mem_filter.mp m
        simp only [active, retain, decide_eq_true_eq] at act
        obtain ⟨hb, eq⟩ := d.job_at mem
        exact show rank b ≤ rank a from eq ▸ hist.2 _ act.1 hb
    · rcases List.mem_cons.mp m with rfl | m
      · trivial
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
        exact hist.1 _ hb
  have high : High (rank a) (norm [Step.free a]) := by simp [High, Step.act, put]
  simpa only [scanEval, run, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, show eval (norm [Step.free a]) = affine a by simp [Step.act, put, eval]]
    using (append_barrier light high).2

structure Ahead (d : Arm A) (g : Block A) (k : ℕ) (u : List (Block A)) (z : State) : Prop where
  cost : z.C ≤ (d.scanEval k g u).C
  mass : z.T = (d.scanEval k g u).T
  history : ∀ j, k ≤ j → j < d.n → j ∉ z.chosen → d.declined j g u

theorem Ahead.start (ht : z.T = (d.afterCharge ∅ 0).T * g.t)
    (hc : z.C = (d.afterCharge ∅ 0).C + (d.afterCharge ∅ 0).T * g.c) :
    d.Ahead g d.n [] z := by
  refine ⟨?_, ?_, fun _ h h' => (h'.not_ge h).elim⟩
  · rw [scan_start, hc]; exact le_rfl
  · rw [scan_start]; exact ht

theorem Ahead.pend (h : d.Ahead g k u z) (a : Block A) (hist : d.Past k u (rank a)) :
    d.Ahead g k (u ++ [a]) (post a.toJob z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [append_pending a hist]
    simp only [post, AffOp.mul_C, affine, h.mass, mul_comm a.c]
    exact add_le_add h.cost le_rfl
  · rw [append_pending a hist, AffOp.mul_T]
    exact (congrArg (a.t * ·) h.mass).trans (mul_comm ..)
  · intro j hk hn skip
    obtain ⟨v, sub, hi, eq⟩ := h.history j hk hn skip
    refine ⟨v, sub.trans (List.prefix_append ..), ?_, eq⟩
    rw [List.drop_append_of_le_length sub.length_le]
    intro b m
    rcases List.mem_append.mp m with m | m
    · exact hi b m
    · rw [List.mem_singleton.mp m]
      exact hist.2 j hk hn

private theorem Ahead.offer (h : d.Ahead g (k+1) u z) (hk : k < d.n)
    (hist : d.Past (k+1) u (rank (d.job k))) :
    d.Ahead g k u (step (d.offer k hk) z) := by
  have pending : ∀ e ∈ u.map Step.free, ∃ b, e = Step.free b ∧ rank b ≤ rank (d.job k) := by
    intro e m
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
    exact ⟨b, rfl, hist.1 b hb⟩
  have alt := d.offer_alternative hk g pending
  obtain ⟨inc, exc⟩ := d.scan_split hk g u
  dsimp only [run] at inc exc
  dsimp only at alt
  rw [← inc, ← exc] at alt
  let a := d.job k
  have learn (eq : (d.scanEval k g u).C = (d.scanEval (k+1) g u).C + a.c * (d.scanEval (k+1) g u).T) :
      d.declined k g u := ⟨u, List.prefix_refl _, by simp [High], eq⟩
  have post_le : z.C + a.c * z.T ≤ (d.scanEval (k+1) g u).C + a.c * (d.scanEval (k+1) g u).T := by
    rw [h.mass]; exact add_le_add h.cost le_rfl
  have same (j) (hj : k+1 ≤ j) (hn : j < d.n) (ne : j ∉ insert k z.chosen) : d.declined j g u :=
    h.history j hj hn (fun m => ne (mem_insert_of_mem m))
  have pick (ht : (d.scanEval k g u).T = a.t * (d.scanEval (k+1) g u).T)
      (hc : a.t * z.C + d.offset k ≤ (d.scanEval k g u).C) : d.Ahead g k u (pre (d.offer k hk) z) := by
    refine ⟨hc, (congrArg (a.t * ·) h.mass).trans ht.symm, ?_⟩
    intro j hj hn ne
    rcases hj.eq_or_lt with rfl | lt
    · exact (ne (mem_insert_self _ _)).elim
    · exact same j lt hn ne
  unfold step
  rcases alt with ⟨eq, ht, _⟩ | ⟨eq, ht, strict, _⟩
  · split
    · rename_i take
      exact pick ht (take.2.le.trans (post_le.trans_eq eq.symm))
    · refine ⟨post_le.trans_eq eq.symm, (congrArg (a.t * ·) h.mass).trans ht.symm, ?_⟩
      intro j hj hn ne
      rcases hj.eq_or_lt with rfl | lt
      · exact learn eq
      · exact h.history _ lt hn ne
  · have ready : d.needed k ⊆ z.chosen := by
      intro j hj
      by_contra ne
      obtain ⟨hj1, hjn, _⟩ := d.mem_needed.mp hj
      exact d.scan_ready hk g u hist.1 hj (h.history j hj1 hjn ne) strict
    have take : Take (d.offer k hk) z := by
      refine ⟨ready, ?_⟩
      change (d.job k).t * z.C + d.offset k < z.C + (d.job k).c * z.T
      rw [h.mass]
      linarith only [strict, eq, mul_le_mul_of_nonneg_left h.cost (sub_nonneg.mpr (d.job_growth hk))]
    rw [ite_eq_left take]
    exact pick ht ((add_le_add (mul_le_mul_of_nonneg_left h.cost a.pos.le) le_rfl).trans_eq eq.symm)

theorem Flow.ahead (h : d.Flow k l e w) (hv : d.Ahead g k u v.state) (tail : List Event)
    (sorted : Sorted (e ++ tail)) (prev : ∀ a ∈ e ++ tail, d.Past k u (level a.job)) :
    d.Ahead g l (u ++ w) (scan e v).state ∧ ∀ a ∈ tail, d.Past l (u ++ w) (level a.job) := by
  induction h generalizing v u with
  | nil => simpa only [List.append_nil, List.nil_append, scan] using And.intro hv prev
  | @pend k l e w a _ ih =>
    change Sorted (Event.pend a.toJob :: (e ++ tail)) at sorted
    change ∀ b ∈ Event.pend a.toJob :: (e ++ tail), d.Past k u (level b.job) at prev
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    have hh := hv.pend a (prev (.pend a.toJob) List.mem_cons_self)
    have ht := ih (v := advance a.toJob v) hh rest (fun b hb =>
      (prev b (List.mem_cons_of_mem _ hb)).pend (level_le (first b hb)))
    rw [List.append_assoc] at ht
    exact ht
  | @left k l e w hk _ ih =>
    change Sorted (Event.left (d.offer k hk) :: (e ++ tail)) at sorted
    change ∀ b ∈ Event.left (d.offer k hk) :: (e ++ tail), d.Past (k+1) u (level b.job) at prev
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    have hh := hv.offer hk (prev (.left (d.offer k hk)) List.mem_cons_self)
    exact ih (v := move (d.offer k hk) v) hh rest (fun b hb =>
      (prev b (List.mem_cons_of_mem _ hb)).left (level_le (first b hb)))

theorem Paid.gate_le (h : d.Paid g 0 u z) : (run (d.gateTape g (u.map Step.free))).C ≤ z.C := by
  obtain ⟨_, hw, he⟩ := d.push g (u.map Step.free) z.chosen
  exact (hw.charge.trans_eq he).trans h.via_le

theorem Ahead.exact_cost (h : d.Ahead g 0 u z) (p : d.Paid g 0 u z) :
    z.C = (run (d.gateTape g (u.map Step.free))).C := by
  exact le_antisymm (h.cost.trans_eq (congrArg AffOp.C (d.scan_zero g u))) p.gate_le

/-- Against an arbitrary mandatory gate and arbitrary pending jobs, an ideal
mask attains the unrestricted normal price of the full arm. -/
theorem reoptimize (d : Arm A) (g : Block A) (u : List (Block A)) :
    ∃ M, d.data.Ideal M ∧ d.via g (u.map Step.free) M =
      (run (d.gateTape g (u.map Step.free))).C := by
  obtain ⟨e, w, flow, order, perm⟩ := d.scan_flow u
  let W := d.afterCharge ∅ 0
  have pos : 0 < W.T := eval_mass_pos _
  let x : Tangent := ⟨⟨W.T * g.t, W.C + W.T * g.c, W.T * g.c, ∅,
    mul_pos pos g.pos, (mul_pos pos g.cost).le⟩, 0⟩
  have paid : d.Paid g d.n [] x.state := Paid.start rfl rfl rfl (by simp [x, W])
  have ahead : d.Ahead g d.n [] x.state := Ahead.start rfl rfl
  have p := (flow.checks paid).1
  have a := (flow.ahead ahead [] (by simpa using order) (fun _ _ => Past.start ..)).1
  rw [List.nil_append] at a p
  refine ⟨(scan e x).state.chosen, p.ideal, le_antisymm ?_ ?_⟩
  · have eq := d.gate_perm g perm
    have h := p.via_le.trans_eq (a.exact_cost p)
    rw [eq] at h
    have via_perm : d.via g (w.map Step.free) (scan e x).state.chosen =
        d.via g (u.map Step.free) (scan e x).state.chosen := by
      rw [via, via]
      have tail := d.post_perm (scan e x).state.chosen perm
      unfold run at tail
      rw [tail]
    exact via_perm.ge.trans h
  · obtain ⟨_, hw, he⟩ := d.push g (u.map Step.free) (scan e x).state.chosen
    exact hw.charge.trans_eq he

end
end JoinOrder.H2.Cutoff.Arm

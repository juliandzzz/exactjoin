import JoinOrderNext.H2Native

/-! # Positive projection: monotonicity and the weighted square
We scan jobs by increasing rank, keeping charge `C`, output `T`, and the
gate-and-pending part `Q` of the charge. At the two settings of the higher
right bit, the output ratio is `t` up to that event, and one afterwards.
An activation on the projecting arm requires positive pending margin. This
allows comparing *discrete* high-bit settings, without tracking a moving
gate or choosing a perturbation that separates its switches. -/

namespace JoinOrder.H2.Positive
open Finset
open scoped Classical
noncomputable section

structure Job where
  t : ℚ
  c : ℚ
  pos : 0 < t
  cost : 0 < c

/-- Rank order in homogeneous coordinates. -/
def Before (j k : Job) : Prop := (j.t - 1) * k.c ≤ (k.t - 1) * j.c

structure State where
  T : ℚ
  C : ℚ
  Q : ℚ
  chosen : Finset ℕ
  pos : 0 < T
  nn : 0 ≤ Q

/-- Adding a pre job changes the pre-only charge by
`(t-1)(C-Q)+s`; `s` is the affine insertion constant. -/
structure Offer extends Job where
  id : ℕ
  need : Finset ℕ
  s : ℚ
  growth : 1 ≤ t

def margin (j : Job) (z : State) := j.c * z.T - (j.t - 1) * z.Q

def post (j : Job) (z : State) : State where
  T := j.t * z.T
  C := z.C + j.c * z.T
  Q := z.Q + j.c * z.T
  chosen := z.chosen
  pos := mul_pos j.pos z.pos
  nn := add_nonneg z.nn (mul_pos j.cost z.pos).le

def pre (j : Offer) (z : State) : State where
  T := j.t * z.T
  C := j.t * z.C + j.s
  Q := j.t * z.Q
  chosen := insert j.id z.chosen
  pos := mul_pos j.pos z.pos
  nn := mul_nonneg j.pos.le z.nn

def Take (j : Offer) (z : State) : Prop :=
  j.need ⊆ z.chosen ∧ j.t * z.C + j.s < z.C + j.c * z.T

/-- Positive pre jobs have nonnegative incremental pre charge whenever
their obligatory prefix has been prepared. -/
def Proper (j : Offer) (z : State) : Prop :=
  j.need ⊆ z.chosen → 0 ≤ (j.t - 1) * (z.C - z.Q) + j.s

def step (j : Offer) (z : State) := if Take j z then pre j z else post j.toJob z

variable {j k : Job} {a : Offer} {x y : State} {t : ℚ}

theorem Take.margin_pos (ha : Take a x) (hp : Proper a x) : 0 < margin a.toJob x := by
  unfold margin
  linarith only [ha.2, hp ha.1]

theorem margin_post (h : Before j k) : margin k (post j x) ≤ margin k x := by
  unfold Before at h
  simp only [margin, post]
  linarith only [mul_le_mul_of_nonneg_right h x.pos.le]

theorem margin_pre : margin k (pre a x) = a.t * margin k x := by
  simp only [margin, pre]; ring

theorem margin_mono (h : Before j k) (hm : 0 < margin k x) : 0 < margin j x := by
  unfold Before at h
  unfold margin at hm ⊢
  apply pos_of_mul_pos_right _ k.cost.le
  linarith only [mul_pos j.cost hm, mul_le_mul_of_nonneg_right h x.nn]

/-- Before the higher event we compare with a replay of the low history
at the larger gate. The pre-only price of this replay does not scale. -/
structure Compare (t : ℚ) (x y : State) : Prop where
  scale : 1 ≤ t
  mass : y.T = t * x.T
  tail : y.Q ≤ t * x.Q
  total : y.C ≤ x.C + (t - 1) * x.Q
  incl : x.chosen ⊆ y.chosen

theorem Compare.take (h : Compare t x y) (hx : Proper a x) (b : Take a x) : Take a y := by
  have m := b.margin_pos hx
  refine ⟨b.1.trans h.incl, ?_⟩
  have e := mul_nonneg (sub_nonneg.mpr h.scale) m.le
  unfold margin at e
  rw [h.mass]
  linarith only [b.2, e, mul_le_mul_of_nonneg_left h.total (sub_nonneg.mpr a.growth)]

theorem Compare.post (h : Compare t x y) (j : Job) : Compare t (post j x) (post j y) := by
  refine ⟨h.scale, ?_, ?_, ?_, h.incl⟩ <;> simp only [Positive.post, h.mass]
  · ring
  · linarith only [h.tail]
  · linarith only [h.total]

theorem Compare.step (h : Compare t x y) (hx : Proper a x) (hy : Proper a y) :
    Compare t (step a x) (step a y) := by
  unfold Positive.step
  by_cases b : Take a x
  · rw [ite_eq_left b, ite_eq_left (h.take hx b)]
    refine ⟨h.scale, ?_, ?_, ?_, insert_subset_insert _ h.incl⟩ <;> simp only [pre, h.mass]
    · ring
    · linarith only [mul_le_mul_of_nonneg_left h.tail a.pos.le]
    · linarith only [mul_le_mul_of_nonneg_left h.total a.pos.le]
  rw [ite_eq_right b]
  split
  · rename_i by'
    have base := h.post a.toJob
    refine ⟨h.scale, base.mass, le_trans ?_ base.tail, le_trans by'.2.le base.total,
      h.incl.trans (subset_insert _ _)⟩
    have m := by'.margin_pos hy
    unfold margin at m
    simp only [pre, Positive.post]
    linarith only [m]
  · exact h.post _

/-- Once a pending event has missed the positive horizon, a later positive
offer cannot start preparation. The high history need not be cheaper then. -/
def Horizon (r : Job) (x : State) : Prop := ∀ j, Before r j → margin j x ≤ 0

theorem closed (m : margin j x ≤ 0) : Horizon j x :=
  fun _ h => le_of_not_gt fun hm => (not_lt_of_ge m) (margin_mono h hm)

theorem Before.trans (h : Before j k) {l : Job} (g : Before k l) : Before j l := by
  unfold Before at *
  apply le_of_mul_le_mul_left _ k.cost
  linarith only [mul_le_mul_of_nonneg_right h l.cost.le, mul_le_mul_of_nonneg_right g j.cost.le]

theorem Before.refl (j : Job) : Before j j := le_rfl

theorem Horizon.post (h : Horizon j x) (b : Before j k) : Horizon k (post k x) :=
  fun _ g => (margin_post g).trans (h _ (b.trans g))

theorem Horizon.skip (h : Horizon j x) (b : Before j a.toJob) (p : Proper a x) : ¬ Take a x :=
  fun g => (not_lt_of_ge (h _ b)) (g.margin_pos p)

/-- After processing the high bit, either the high history dominates at
equal mass or there can be no more activations in the low history. -/
def After (j : Job) (x y : State) := Compare 1 x y ∨ Horizon j x

theorem Compare.cross (h : Compare j.t x y) : After j (Positive.post j x) y := by
  by_cases m : 0 < margin j x
  · left
    refine ⟨le_rfl, ?_, ?_, ?_, h.incl⟩ <;> simp only [Positive.post, h.mass]
    · ring
    · unfold margin at m; linarith only [h.tail, m]
    · unfold margin at m; linarith only [h.total, m]
  · exact Or.inr ((closed (le_of_not_gt m)).post (Before.refl j))

theorem After.post (h : After j x y) (b : Before j k) : After k (post k x) (post k y) :=
  h.imp (fun g => g.post _) (fun g => g.post b)

theorem After.take (h : After j x y) (b : Before j a.toJob) (p : Proper a x) (g : Take a x) :
    Take a y := h.elim (fun t => t.take p g) (fun t => (t.skip b p g).elim)

theorem After.step (h : After j x y) (b : Before j a.toJob) (p : Proper a x) (q : Proper a y) :
    After a.toJob (step a x) (step a y) := by
  rcases h with h | h
  · exact Or.inl (h.step p q)
  · right
    rw [Positive.step, ite_eq_right (h.skip b p)]
    exact h.post b


/-- State and slope with respect to the lower right event. -/
structure Tangent where
  state : State
  slope : ℚ

variable {v w : Tangent}

def Safe (j : Job) (v : Tangent) : Prop := 0 < v.slope → Horizon j v.state

def advance (j : Job) (v : Tangent) : Tangent := ⟨post j v.state, v.slope⟩

def move (a : Offer) (v : Tangent) : Tangent :=
  ⟨step a v.state, if Take a v.state then a.t * v.slope else v.slope⟩

theorem Safe.advance (h : Safe j v) (b : Before j k) : Safe k (advance k v) :=
  fun hs => (h hs).post b

theorem Safe.move (h : Safe j v) (b : Before j a.toJob) (p : Proper a v.state) :
    Safe a.toJob (move a v) := by
  intro hp
  by_cases hv : Take a v.state
  · have hs : 0 < a.t * v.slope := by simpa [Positive.move, hv] using hp
    exact ((h (pos_of_mul_pos_right hs a.pos.le)).skip b p hv).elim
  · have hs : 0 < v.slope := by simpa [Positive.move, hv] using hp
    simpa [Positive.move, step, hv] using (h hs).post b

structure Bend (t : ℚ) (j : Job) (v w : Tangent) : Prop where
  slope : w.slope ≤ t * v.slope
  safe : Safe j w

theorem Bend.advance (h : Bend t j v w) (b : Before j k) :
    Bend t k (advance k v) (advance k w) := ⟨h.slope, h.safe.advance b⟩

theorem Bend.move (h : Bend t j v w) (b : Before j a.toJob) (p : Proper a w.state)
    (mon : Take a v.state → Take a w.state) : Bend t a.toJob (move a v) (move a w) := by
  refine ⟨?_, h.safe.move b p⟩
  simp only [Positive.move]
  by_cases hv : Take a v.state
  · rw [ite_eq_left hv, ite_eq_left (mon hv)]
    linarith only [mul_le_mul_of_nonneg_left h.slope a.pos.le]
  rw [ite_eq_right hv]
  split
  · rename_i hw
    have hn := le_of_not_gt (fun hpos => (h.safe hpos).skip b p hw)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.growth) hn, h.slope]
  · exact h.slope

/-- Interpolate the lower bit with pre multiplier `1 + (t-1)θ` and the
remaining same-rank block deferred. `T,Q` here already include the pre
multiplier. At `θ=1` the residual block is the identity. -/
structure Setting (j : Job) where
  θ : ℚ
  lo : 0 ≤ θ
  hi : θ ≤ 1
  growth : 1 ≤ j.t

def Setting.factor (q : Setting j) := 1 + (j.t - 1) * q.θ

theorem Setting.pos (q : Setting j) : 0 < q.factor :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr q.growth) q.lo)

def residual (q : Setting j) (x : State) : Tangent where
  state :=
    { T := j.t * x.T / q.factor
      C := x.C + (1 - q.θ) * j.c * x.T / q.factor
      Q := x.Q + (1 - q.θ) * j.c * x.T / q.factor
      chosen := x.chosen
      pos := div_pos (mul_pos j.pos x.pos) q.pos
      nn := add_nonneg x.nn (div_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr q.hi) j.cost.le) x.pos.le) q.pos.le) }
  slope := -margin j x / q.factor

theorem residual_margin (q : Setting j) (x : State) :
    margin j (residual q x).state = margin j x := by
  simp only [margin, residual]
  have hp := q.pos.ne'
  field_simp
  unfold Setting.factor; ring

theorem Compare.residual (q : Setting j) (h : Compare t x y) :
    Compare t (residual q x).state (residual q y).state ∧ Bend t j (residual q x) (residual q y) := by
  refine ⟨⟨h.scale, ?_, ?_, ?_, h.incl⟩, ?_, ?_⟩
  · simp only [Positive.residual, h.mass]; ring
  · simp only [Positive.residual, h.mass, div_eq_mul_inv]; linarith only [h.tail]
  · simp only [Positive.residual, h.mass, div_eq_mul_inv]; linarith only [h.total]
  · simp only [Positive.residual, margin, h.mass, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ q.pos.le
    linarith only [mul_le_mul_of_nonneg_left h.tail (sub_nonneg.mpr q.growth)]
  · intro hm
    apply closed
    rw [residual_margin]
    have hs : 0 < -margin j y / q.factor := hm
    linarith only [(div_pos_iff_of_pos_right q.pos).mp hs]

structure Middle (i j : Job) (v w : Tangent) : Prop where
  compare : Compare i.t v.state w.state
  bend : Bend i.t j v w

structure Late (t : ℚ) (j : Job) (v w : Tangent) : Prop where
  cmp : After j v.state w.state
  bend : Bend t j v w

variable {i : Job}

theorem Middle.start (q : Setting j) (h : Compare i.t x y) :
    Middle i j (residual q x) (residual q y) :=
  ⟨(h.residual q).1, (h.residual q).2⟩

theorem Middle.advance (h : Middle i j v w) (b : Before j k) :
    Middle i k (advance k v) (advance k w) := ⟨h.compare.post _, h.bend.advance b⟩

theorem Middle.move (h : Middle i j v w) (b : Before j a.toJob) (p : Proper a v.state)
    (q : Proper a w.state) : Middle i a.toJob (move a v) (move a w) :=
  ⟨h.compare.step p q, h.bend.move b q (h.compare.take p)⟩

theorem Middle.cross (h : Middle i j v w) (b : Before j i) :
    Late i.t i (Positive.advance i v) w :=
  ⟨h.compare.cross, h.bend.slope, fun hp l bl => h.bend.safe hp l (b.trans bl)⟩

theorem Late.advance (h : Late t j v w) (b : Before j k) :
    Late t k (advance k v) (advance k w) := ⟨h.cmp.post b, h.bend.advance b⟩

theorem Late.move (h : Late t j v w) (b : Before j a.toJob) (p : Proper a v.state)
    (q : Proper a w.state) : Late t a.toJob (move a v) (move a w) :=
  ⟨h.cmp.step b p q, h.bend.move b q (h.cmp.take b p)⟩

end
end JoinOrder.H2.Positive

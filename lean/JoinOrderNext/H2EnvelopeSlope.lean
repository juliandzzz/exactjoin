module

public import JoinOrderNext.H2EnvelopeOrder

@[expose] public section

/-! # Backward propagation along selected trajectories

At a job on arm `i`, compare the two choices on the *same* lower mask.
Optimality makes this comparison decisive, including the strict pre case.
The corrected slope is updated by an increasing minimum, plus the nonnegative
gap between successive corrections times the current opposite coordinate. -/

namespace JoinOrder.H2.Envelope
noncomputable section

variable (d : Seed)

def after (j : Block) (js : List Block) (X : Point) : Point :=
  move j (bit d j js X) X

theorem pos_after (j : Block) (js : List Block) {X : Point} (hx : Pos X) :
    Pos (after d j js X) := pos_move _ _ hx

def lower (j : Block) (js : List Block) (i : Bool) (X : Point) : ℚ :=
  slope d js j.a i (after d j js X)

private theorem branch_diff (j : Block) (js : List Block) (X : Point) :
    let p := win d js (after d j js X)
    (push j (mass d js) true p).price X - (push j (mass d js) false p).price X =
      X j.arm * ((1-j.t) * lower d j js j.arm X - j.s) := by
  dsimp only
  unfold lower slope
  have h : after d j js X (!j.arm) = X (!j.arm) := by simp [after, move]
  rw [h, Plan.price_at _ X j.arm, Plan.price_at (push _ _ false _) X j.arm]
  simp [push, Block.cost]; ring

/-- A tie with the same lower mask already forces a deferred head. -/
theorem bit_lower (j : Block) (js : List Block) {X : Point} (hx : Pos X) :
    bit d j js X = true ↔ (1-j.t) * lower d j js j.arm X ≤ j.s := by
  let p := win d js (after d j js X)
  let q := push j (mass d js) true p
  let r := push j (mass d js) false p
  have h (b : Bool) := win_beats d (j :: js) X (push j (mass d js) b p)
    (by rw [full]; exact mem_extend.mpr ⟨_, _, win_mem d js _, rfl⟩)
  have w : win d (j :: js) X = push j (mass d js) (bit d j js X) p := rfl
  have diff : q.price X - r.price X = X j.arm * ((1-j.t) * lower d j js j.arm X - j.s) :=
    branch_diff d j js X
  constructor
  · intro hb
    have e : win d (j :: js) X = q := by rw [w, hb]
    have l : q.price X ≤ r.price X := e ▸ (h false).1
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (hx j.arm)
    rw [← diff]; exact sub_nonpos.mpr l
  · intro hs
    have l : q.price X ≤ r.price X := sub_nonpos.mp (diff.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (hx _).le (sub_nonpos.mpr hs)))
    by_contra hb
    have e : win d (j :: js) X = r := by rw [w, Bool.eq_false_iff.mpr hb]
    have f : Beats X r q := e ▸ h true
    have lt : r.word < q.word := List.Lex.rel (by decide : false < true)
    exact (not_le_of_gt lt) (f.2 l)

theorem bit_of_lower (j : Block) (js : List Block) {X Y : Point} (hx : Pos X) (hy : Pos Y)
    (hl : lower d j js j.arm X ≤ lower d j js j.arm Y) : bit d j js Y ≤ bit d j js X := by
  apply Bool.le_iff_imp.mpr
  intro h; rw [bit_lower d j js hx]
  exact (mul_le_mul_of_nonneg_left hl (sub_pos.mpr j.lt).le).trans ((bit_lower d j js hy).mp h)

private theorem slope_step (j : Block) (js : List Block) (i : Bool) (a : ℚ) (X : Point) :
    slope d (j :: js) a i X =
      (if j.arm = i ∧ bit d j js X = false then j.t * lower d j js i X + j.s
        else lower d j js i X) + (a-j.a) * mass d (j :: js) * X (!i) := by
  unfold lower slope after
  rw [win_cons]
  cases b : bit d j js X <;> cases i <;> cases e : j.arm <;>
    simp [move, push, Block.cost, mass, e] <;> ring

private theorem slope_min (j : Block) (js : List Block) (i : Bool) (a : ℚ)
    {X : Point} (hx : Pos X) :
    slope d (j :: js) a i X =
      (if j.arm = i then min (j.t * lower d j js i X + j.s) (lower d j js i X)
        else lower d j js i X) + (a-j.a) * mass d (j :: js) * X (!i) := by
  rw [slope_step]
  by_cases e : j.arm = i
  · subst i
    have h := bit_lower d j js hx
    cases b : bit d j js X
    · have hlt := not_le.mp (mt h.mpr (by simp [b]))
      simp [min_eq_left (show j.t * lower d j js j.arm X + j.s ≤ lower d j js j.arm X
        by linarith only [hlt])]
    · have hle := h.mp b
      simp [min_eq_right (show lower d j js j.arm X ≤ j.t * lower d j js j.arm X + j.s
        by linarith only [hle])]
  · simp [e]

/-- A strict reversal of the corrected slopes persists through a step
as long as the opposite coordinate is still weakly ordered. -/
theorem lower_strict (j : Block) (js : List Block) (i : Bool) {a : ℚ} (ha : j.a ≤ a)
    {X Y : Point} (hx : Pos X) (hy : Pos Y) (opp : X (!i) ≤ Y (!i))
    (hs : slope d (j :: js) a i Y < slope d (j :: js) a i X) :
    lower d j js i Y < lower d j js i X := by
  rw [slope_min d j js i a hx, slope_min d j js i a hy] at hs
  apply lt_of_not_ge
  intro l
  apply (not_le_of_gt hs)
  apply add_le_add _ (mul_le_mul_of_nonneg_left opp
    (mul_nonneg (sub_nonneg.mpr ha) (mass_pos d _).le))
  split
  · exact min_le_min (add_le_add_left (mul_le_mul_of_nonneg_left l j.pos.le) _) l
  · exact l

end
end JoinOrder.H2.Envelope

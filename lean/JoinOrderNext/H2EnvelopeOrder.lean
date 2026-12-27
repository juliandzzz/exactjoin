module

public import JoinOrderNext.H2EnvelopeCore

@[expose] public section

/-! # The reciprocal-rank correction

Adding `a K X Y` to the objective makes a post at reciprocal rank `a`
cost exactly the old corrected value. Differences between successive
corrections are nonnegative, so the corrected lower envelope is supermodular
at each layer. This yields opposite-order preservation directly for binary
decisions, including boundaries. -/

namespace JoinOrder.H2.Envelope
noncomputable section

/-- Decreasing negative ranks, equivalently decreasing `c/(1-t)`. -/
def Ranked (js : List Block) : Prop := js.Pairwise (fun j k => k.a ≤ j.a)

theorem ranked_iff (js : List Block) :
    Ranked js ↔ js.Pairwise (fun j k => k.rank ≤ j.rank) := by
  simp only [Ranked, Block.rank_le]

theorem ranked_cons {j : Block} {js : List Block} :
    Ranked (j :: js) ↔ (∀ k ∈ js, k.a ≤ j.a) ∧ Ranked js := List.pairwise_cons

variable (d : Seed)

def corrected (js : List Block) (a : ℚ) (X : Point) : ℚ :=
  (win d js X).price X + a * mass d js * X false * X true

def surface (js : List Block) (a : ℚ) (i : Bool) (x y : ℚ) : ℚ :=
  corrected d js a (point i x y)

def slope (js : List Block) (a : ℚ) (i : Bool) (X : Point) : ℚ :=
  (win d js X).lin i + X (!i) * ((win d js X).mix + a * mass d js)

private theorem surf_support (js : List Block) (a : ℚ) (i : Bool) :
    Supports (surface d js a i) := by
  intro x y _ _
  refine ⟨slope d js a i (point i x y), ?_⟩
  intro u _
  have h := (win_beats d js (point i u y) _ (win_mem d js (point i x y))).1
  unfold surface corrected slope
  refine (add_le_add_left h _).trans ?_
  cases i <;> simp [Plan.price, point] <;> linarith

private theorem move_pre (j : Block) (x y : ℚ) :
    move j false (point j.arm x y) = point j.arm (j.t*x) y := by
  funext i; by_cases e : j.arm = i <;> simp [move, point, e]

private theorem move_post (j : Block) (X : Point) : move j true X = X := by
  funext i; simp [move]

private theorem branch_corr (j : Block) (js : List Block) (b : Bool) (a x y : ℚ) :
    let X := point j.arm x y
    (push j (mass d js) b (win d js (move j b X))).price X +
      a * mass d (j :: js) * X false * X true =
    (if b then surface d js j.a j.arm x y else surface d js j.a j.arm (j.t*x) y + j.s*x)
      + (a-j.a)*mass d (j :: js)*x*y := by
  dsimp only; rw [price_push]
  cases b
  · rw [move_pre]; unfold surface corrected
    cases e : j.arm <;> simp [point, mass] <;> ring
  · rw [move_post]; unfold surface corrected
    cases e : j.arm <;> simp [point, mass, Block.cost] <;> ring

theorem bit_iff (j : Block) (js : List Block) (x y : ℚ) :
    bit d j js (point j.arm x y) = true ↔
    surface d js j.a j.arm x y ≤ surface d js j.a j.arm (j.t*x) y + j.s*x := by
  simp only [bit, defer, decide_eq_true_eq]
  rw [← add_le_add_iff_right (j.a * mass d (j :: js) * point j.arm x y false *
    point j.arm x y true), branch_corr, branch_corr]
  simp

private theorem surf_cons (j : Block) (js : List Block) (a : ℚ) :
    surface d (j :: js) a j.arm = fun x y =>
      stepMin j.t j.s (surface d js j.a j.arm) x y + (a-j.a)*mass d (j :: js)*x*y := by
  funext x y
  generalize he : bit d j js (point j.arm x y) = b
  conv_lhs => unfold surface corrected
  rw [win_cons, he, branch_corr]
  cases b
  · have h := not_le.mp (mt (bit_iff d j js x y).mpr (by simp [he]))
    rw [stepMin, min_eq_left h.le]; rfl
  · have h := (bit_iff d j js x y).mp he
    rw [stepMin, min_eq_right h]; rfl

private theorem surf_flip (js : List Block) (a : ℚ) (i : Bool) :
    surface d js a (!i) = fun x y => surface d js a i y x := by
  funext x y; unfold surface; congr 1; funext j; cases i <;> cases j <;> rfl

theorem super_surface (js : List Block) (hr : Ranked js) (a : ℚ) (ha : 0 ≤ a)
    (bound : ∀ j ∈ js, j.a ≤ a) (i : Bool) : Super (surface d js a i) := by
  induction js generalizing a i with
  | nil =>
    intro x u y v hx hxu hy hyv
    have h := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1 + a by linarith) d.pos.le)
      (sub_nonneg.mpr hxu)) (sub_nonneg.mpr hyv)
    cases i <;> simp [surface, corrected, win, seedPlan, Plan.price, point, mass] <;>
      linarith only [h]
  | cons j js ih =>
    obtain ⟨low, rank⟩ := ranked_cons.mp hr
    have S := ih rank j.a j.apos.le low j.arm
    have H : Super (surface d (j :: js) a j.arm) := by
      rw [surf_cons]
      exact (S.step (surf_support d js j.a j.arm) j.pos j.lt j.s).addMixed
        (mul_nonneg (sub_nonneg.mpr (bound j (by simp))) (mass_pos d _).le)
    by_cases e : i = j.arm
    · exact e.symm ▸ H
    · have eq : i = !j.arm := by revert e; cases i <;> cases j.arm <;> simp
      rw [eq, surf_flip]; exact H.flip

theorem bit_mono (j : Block) (js : List Block) (hr : Ranked (j :: js))
    {X Y : Point} (hx : Pos X) (hy : Pos Y)
    (own : X j.arm ≤ Y j.arm) (opp : Y (!j.arm) ≤ X (!j.arm)) :
    bit d j js X ≤ bit d j js Y := by
  have h := ranked_cons.mp hr
  have S := super_surface d js h.2 j.a j.apos.le h.1 j.arm
  have test (P : Point) := bit_iff d j js (P j.arm) (P (!j.arm))
  simp only [point_self] at test
  exact Bool.le_iff_imp.mpr fun b => (test Y).mpr (S.post (surf_support d js j.a j.arm)
    j.pos j.lt (hx _) own (hy _) opp ((test X).mp b))

end
end JoinOrder.H2.Envelope

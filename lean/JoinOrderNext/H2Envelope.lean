module

public import JoinOrderNext.H2EnvelopeSlope
public import JoinOrderNext.H2EnvelopeVC

@[expose] public section

/-! # A polynomial lower envelope for the negative stage

`envelope_cons` updates the entire canonical envelope from the previous one;
`envelope_cover` gives an exact minimum for every positive rational point.
`envelope_card` bounds every ranked layer, including ties, by `(n+1)^4`.
The two ingredients are opposite-order preservation (`bit_mono`) and
backward propagation of strict slope differences (`lower_strict`). Together
they rule out more than one switch in the unequal bits of each arm. -/

namespace JoinOrder.H2.Envelope
open Finset
open scoped Classical
noncomputable section

variable (d : Seed)

def trace (js : List Block) (i : Bool) (X : Point) : List Bool :=
  armWord i js (win d js X).word

private theorem trace_cons (j : Block) (js : List Block) (i : Bool) (X : Point) :
    trace d (j :: js) i X =
      if j.arm = i then bit d j js X :: trace d js i (after d j js X)
      else trace d js i (after d j js X) := by
  unfold trace; rw [win_cons]; rfl

private theorem after_le (j : Block) (js : List Block) (i : Bool)
    {X Y : Point} (hx : Pos X) (own : X i ≤ Y i)
    (bits : j.arm = i → bit d j js X ≤ bit d j js Y) :
    after d j js X i ≤ after d j js Y i := by
  unfold after move
  by_cases e : j.arm = i
  · have l := bits e
    cases bx : bit d j js X <;> cases by' : bit d j js Y <;> simp [e]
    · exact mul_le_mul_of_nonneg_left own j.pos.le
    · exact (mul_le_of_le_one_left (hx i).le j.lt.le).trans own
    · simp [bx, by', Bool.le_iff_imp] at l
    · exact own
  · simpa [e] using own

/-- From opposite order on the inputs, the two optimal trajectories stay
oppositely ordered, with all decisions on the smaller arm weakly smaller. -/
theorem below_of_opposite (js : List Block) (hr : Ranked js) (i : Bool)
    {X Y : Point} (hx : Pos X) (hy : Pos Y) (own : X i ≤ Y i) (opp : Y (!i) ≤ X (!i)) :
    Below (trace d js i X) (trace d js i Y) := by
  induction js generalizing X Y with
  | nil => trivial
  | cons j js ih =>
    have hi : j.arm = i → bit d j js X ≤ bit d j js Y := by
      intro e; exact bit_mono d j js hr hx hy (e.symm ▸ own) (by rw [e]; exact opp)
    have ho : j.arm = !i → bit d j js Y ≤ bit d j js X := by
      intro e; apply bit_mono d j js hr hy hx
      · rw [e]; exact opp
      · simpa [e] using own
    have tail := ih (ranked_cons.mp hr).2 (pos_after d j js hx) (pos_after d j js hy)
      (after_le d j js i hx own hi) (after_le d j js (!i) hy opp ho)
    rw [trace_cons, trace_cons]
    split
    · exact ⟨hi (by assumption), tail⟩
    · exact tail

private theorem below_of_slope (js : List Block) (hr : Ranked js) (i : Bool)
    {X Y : Point} (hx : Pos X) (hy : Pos Y) (own : X i ≤ Y i)
    {a : ℚ} (hi : ∀ j ∈ js, j.a ≤ a) (hs : slope d js a i Y < slope d js a i X) :
    Below (trace d js i X) (trace d js i Y) := by
  induction js generalizing X Y a with
  | nil => trivial
  | cons j js ih =>
    rcases le_total (Y (!i)) (X (!i)) with opp | opp
    · exact below_of_opposite d _ hr i hx hy own opp
    have l := lower_strict d j js i (hi j (by simp)) hx hy opp hs
    have b : j.arm = i → bit d j js X ≤ bit d j js Y := by
      intro e; apply bit_of_lower d j js hy hx; rw [e]; exact l.le
    have tail := ih (ranked_cons.mp hr).2 (pos_after d j js hx) (pos_after d j js hy)
      (after_le d j js i hx own b) (ranked_cons.mp hr).1 l
    rw [trace_cons, trace_cons]
    split
    · exact ⟨b (by assumption), tail⟩
    · exact tail

/-- Starting with the opposite coordinate smaller, a `0:1` difference
precludes any later `1:0` on this arm. The other orientation follows by
exchanging the parameter points. -/
theorem trace_turn (js : List Block) (hr : Ranked js) (i : Bool)
    {X Y : Point} (hx : Pos X) (hy : Pos Y) (opp : X (!i) ≤ Y (!i)) :
    Turn (trace d js i X) (trace d js i Y) := by
  induction js generalizing X Y with
  | nil => trivial
  | cons j js ih =>
    rcases le_total (Y i) (X i) with own | own
    · exact (below_of_opposite d _ hr i hy hx own opp).reverseTurn
    have r := ranked_cons.mp hr
    have px := pos_after d j js hx
    have py := pos_after d j js hy
    rw [trace_cons, trace_cons]
    split
    next e =>
      constructor
      · apply ih r.2 px py
        simpa [after, move, e] using opp
      · intro b
        have l : lower d j js i Y < lower d j js i X := by
          apply lt_of_not_ge; intro h
          exact (not_le_of_gt b) (bit_of_lower d j js hx hy (by rw [e]; exact h))
        exact below_of_slope d js r.2 i px py (after_le d j js i hx own (fun _ => b.le)) r.1 l
    next e =>
      rcases le_total (after d j js X (!i)) (after d j js Y (!i)) with h | h
      · exact ih r.2 px py h
      · exact (below_of_opposite d js r.2 i px py
          (after_le d j js i hx own (fun eq => (e eq).elim)) h).turn

def masks (js : List Block) (i : Bool) : Finset (List Bool) :=
  (envelope d js).image fun p => armWord i js p.word

theorem masks_card (js : List Block) (hr : Ranked js) (i : Bool) :
    2 * (masks d js i).card ≤ armLen i js * (armLen i js + 1) + 2 := by
  apply card_of_turn
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact arm_length d js i p (envelope_subset d js hp)
  · intro u hu v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    obtain ⟨X, hx, rfl⟩ := (mem_envelope d js p).mp hp
    obtain ⟨Y, hy, rfl⟩ := (mem_envelope d js q).mp hq
    exact (le_total (X (!i)) (Y (!i))).imp (trace_turn d js hr i hx hy)
      (trace_turn d js hr i hy hx)

theorem envelope_card_arms (js : List Block) (hr : Ranked js) :
    (envelope d js).card ≤ (armLen false js + 1)^2 * (armLen true js + 1)^2 := by
  have h (i : Bool) : (masks d js i).card ≤ (armLen i js + 1)^2 := by
    nlinarith only [masks_card d js hr i]
  apply le_trans _ (Nat.mul_le_mul (h false) (h true))
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (armWord false js p.word, armWord true js p.word))
  · intro p hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩
  · intro p hp q hq h
    apply arms_injective d js (envelope_subset d js hp) (envelope_subset d js hq)
    intro i; cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

private theorem armLen_le (js : List Block) (i : Bool) : armLen i js ≤ js.length := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [armLen, List.length_cons]; split <;> omega

/-- Unconditional width bound for any ranked negative stage, including
degeneracies of the planes and ties of the ranks. -/
theorem envelope_card (js : List Block) (hr : Ranked js) :
    (envelope d js).card ≤ (js.length + 1)^4 := by
  have h (i : Bool) := Nat.pow_le_pow_left (Nat.add_le_add_right (armLen_le js i) 1) 2
  exact (envelope_card_arms d js hr).trans
    ((Nat.mul_le_mul (h false) (h true)).trans (pow_add _ 2 2).symm.le)

private theorem armLen_sum (js : List Block) :
    armLen false js + armLen true js = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => cases e : j.arm <;> simp [armLen, e] <;> omega

/-- A literal `n^4` bound once there are at least two blocks. One block
can have two different winners, so `n^4` alone does not cover that case. -/
theorem envelope_quartic (js : List Block) (hr : Ranked js) (hn : 2 ≤ js.length) :
    (envelope d js).card ≤ js.length^4 := by
  apply (envelope_card_arms d js hr).trans
  rw [← mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  apply Nat.pow_le_pow_left
  rw [← armLen_sum] at hn ⊢
  generalize armLen false js = l, armLen true js = r at *
  rcases Nat.eq_zero_or_pos l with h | h
  · subst l; nlinarith
  rcases Nat.eq_zero_or_pos r with g | g
  · subst r; nlinarith
  exact Nat.mul_le_mul (by omega) (by omega) |>.trans (sq (l+r)).symm.le

/-- Each new layer needs at most two branches per surviving plan; no
assumption about the cardinality of an externally supplied frontier. -/
theorem candidates_card (j : Block) (js : List Block) (hr : Ranked js) :
    (extend j (mass d js) (envelope d js)).card ≤ 2 * (js.length+1)^4 := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (envelope_card d js hr))
    (card_image_le.trans (envelope_card d js hr)))

/-- A single polynomial family suffices simultaneously at all positive
outer cardinalities, with high-first lexicographic deferral on every tie. -/
theorem sufficient (js : List Block) (hr : Ranked js) :
    ∃ C ⊆ full d js, C.card ≤ (js.length+1)^4 ∧
      ∀ X, Pos X → ∃ p ∈ C, ∀ q ∈ full d js, Beats X p q :=
  ⟨envelope d js, envelope_subset d js, envelope_card d js hr, fun _ => envelope_cover d js⟩

end
end JoinOrder.H2.Envelope

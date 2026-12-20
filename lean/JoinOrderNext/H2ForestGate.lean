import JoinOrderNext.H2ForestBase

/-! # Gate projection with a fixed foreign order

The opposite post-merge word is kept as a chain, not relaxed to independent
jobs. This lets a second projection change the interleaving without breaking
the first physical realization, even for equal ranks. -/

namespace JoinOrder.H2.Forest
open Cutoff Spine
noncomputable section
variable {V : Type*} {s t : Tape V} {u v w f l r : List (Block V)} {g : Block V}

/-- A side gives the schedules before and after the crossing, without recording
which gaps of the other side the pending jobs will occupy. -/
abbrev Wing (V : Type*) := List (Block V) → List (Block V) → Prop

def split (s : Tape V) : Wing V := fun l r =>
  ∃ p u, Divide s p u ∧ Cutoff.Schedule p l ∧ r.Perm u

def splice (P : Wing V) (g : Block V) (f w : List (Block V)) : Prop :=
  ∃ l r q, P l r ∧ Weave r f q ∧ w = l ++ g :: q

/-- Uniform in both the prepared opposite multiplier and the actual sequence
of foreign jobs remaining after crossing. -/
def Matches (P : Wing V) (s : Tape V) : Prop :=
  ∀ (g : Block V) (f : List (Block V)),
    (∃ w, splice P g f w ∧ eval w = run (s ++ .path g :: f.map Step.path)) ∧
    ∀ w, splice P g f w → (run (s ++ .path g :: f.map Step.path)).C ≤ (eval w).C

private theorem weave_cut (h : Weave u v (l ++ r)) :
    ∃ a b c d, u = a ++ b ∧ v = c ++ d ∧ Weave a c l ∧ Weave b d r := by
  induction l generalizing u v with
  | nil => exact ⟨[], u, [], v, rfl, rfl, .nil, h⟩
  | cons x l ih =>
    cases h with
    | left _ h =>
      obtain ⟨a, b, c, d, rfl, rfl, hl, hr⟩ := ih h
      exact ⟨x :: a, b, c, d, rfl, rfl, .left x hl, hr⟩
    | right _ h =>
      obtain ⟨a, b, c, d, rfl, rfl, hl, hr⟩ := ih h
      exact ⟨a, b, x :: c, d, rfl, rfl, .right x hl, hr⟩

private theorem free_iff : Cutoff.Schedule (u.map Step.free ++ t) w ↔
    ∃ a f, a.Perm u ∧ Cutoff.Schedule t f ∧ Weave a f w := by
  induction u generalizing w with
  | nil =>
    constructor
    · exact fun h => ⟨[], w, .nil, h, (Weave.self w).flip⟩
    · rintro ⟨a, f, ha, hf, hw⟩
      rw [ha.eq_nil] at hw
      rwa [hw.empty]
  | cons x u ih =>
    constructor
    · intro h
      cases h with
      | @free _ l r _ h =>
        obtain ⟨a, f, ha, hf, hw⟩ := ih.mp h
        obtain ⟨p, q, m, n, rfl, rfl, hl, hr⟩ := weave_cut hw
        exact ⟨_, _, List.perm_middle.trans (ha.cons x), hf, hl.append (.left x hr)⟩
    · rintro ⟨a, f, ha, hf, hw⟩
      obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp (ha.symm.subset List.mem_cons_self)
      obtain ⟨m, n, l, r, rfl, rfl, hl, hr⟩ := hw.extract
      exact .free x (ih.mpr ⟨_, _, (List.perm_middle.symm.trans ha).cons_inv, hf, hl.append hr⟩)

private theorem chain_eq (h : Cutoff.Schedule (f.map Step.path) w) : w = f := by
  induction f generalizing w with
  | nil => cases h; rfl
  | cons x f ih => cases h with | path _ h => rw [ih h]

private theorem chain (f : List (Block V)) : Cutoff.Schedule (f.map Step.path) f := by
  induction f with
  | nil => exact .nil
  | cons x f ih => exact .path x ih

private theorem split_chain (h : Cutoff.Schedule (s ++ .path g :: f.map Step.path) w) :
    splice (split s) g f w := by
  induction s generalizing w with
  | nil =>
    cases h with
    | path _ h =>
      rw [chain_eq h]
      exact ⟨[], [], f, ⟨[], [], .nil, .nil, .nil⟩, (Weave.self _).flip, rfl⟩
  | cons e s ih =>
    rw [List.cons_append] at h
    cases h with
    | path a h =>
      obtain ⟨l, r, q, ⟨p, u, d, hl, hr⟩, hw, rfl⟩ := ih h
      exact ⟨a :: l, r, q, ⟨_, _, .path a d, .path a hl, hr⟩, hw, rfl⟩
    | @free _ x y a h =>
      obtain ⟨l, r, q, ⟨p, u, d, hl, hr⟩, hw, e⟩ := ih h
      have pre (b : List (Block V)) (ex : l = x ++ b) (ey : y = b ++ g :: q) :
          splice (split (.free a :: s)) g f (x ++ a :: y) := by
        rw [ex] at hl
        exact ⟨_, _, _, ⟨_, _, .pre a d, .free a hl, hr⟩, hw, by rw [ey, List.append_assoc]; rfl⟩
      rcases List.append_eq_append_iff.mp e with ⟨b, ex, ey⟩ | ⟨b, ex, ey⟩
      · exact pre b ex ey
      cases b with
      | nil => exact pre [] (by simpa using ex.symm) ey.symm
      | cons c b =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj ey
        obtain ⟨j, k, m, n, rfl, rfl, hb, hy⟩ := weave_cut hw
        exact ⟨l, _, _, ⟨_, _, .post a d, hl, List.perm_middle.trans (hr.cons a)⟩,
          hb.append (.left a hy), by rw [ex, List.append_assoc]; rfl⟩

private theorem join_chain (h : splice (split s) g f w) :
    Cutoff.Schedule (s ++ .path g :: f.map Step.path) w := by
  obtain ⟨l, r, q, ⟨p, u, d, hl, hr⟩, hw, rfl⟩ := h
  exact d.join hl (free_iff.mpr ⟨_, _, hr, .path g (chain f), .right g hw⟩)

theorem matches_split (s : Tape V) : Matches (split s) s := by
  intro g f
  obtain ⟨w, hw, _, e⟩ := norm_realizable (s ++ .path g :: f.map Step.path)
  exact ⟨⟨_, split_chain hw, e⟩, fun _ h => (join_chain h).charge⟩

/-- Scaled price, including the junction itself. -/
def total (l r w : List (Block V)) :=
  (eval l).C + (eval r).C + (eval l).T * (eval r).T * (1 + (eval w).C)

def jointly (P Q : Wing V) (z : ℚ) : Prop :=
  ∃ l u r v w, P l u ∧ Q r v ∧ Weave u v w ∧ total l r w ≤ z

variable {P Q W : Wing V} {z : ℚ}

private theorem jointly_symm : jointly P Q z → jointly Q P z := by
  rintro ⟨l, u, r, v, w, hl, hr, hw, h⟩
  refine ⟨r, v, l, u, w, hr, hl, hw.flip, ?_⟩
  simpa only [total, add_comm (eval r).C (eval l).C, mul_comm (eval r).T (eval l).T] using h

private def bridge (r : List (Block V)) : Block V where
  t := (eval r).T
  c := (eval r).T
  pos := eval_mass_pos _
  cost := eval_mass_pos _
  word := []

private theorem total_eq (l r w : List (Block V)) :
    total l r w = (eval r).C + (eval (l ++ bridge r :: w)).C := by
  simp only [total, eval_append, eval_cons, affine, bridge, AffOp.mul_C]
  ring

private theorem project (hp : Matches P s) (hq : Matches Q s) (h : jointly P W z) :
    jointly Q W z := by
  obtain ⟨l, u, r, v, w, hl, hr, hw, h⟩ := h
  have le := (hp (bridge r) v).2 _ ⟨l, u, w, hl, hw, rfl⟩
  obtain ⟨_, ⟨a, b, c, ha, hc, rfl⟩, e⟩ := (hq (bridge r) v).1
  refine ⟨a, b, r, v, c, ha, hr, hc, le_trans ?_ h⟩
  rw [total_eq, total_eq l r w, e]
  exact add_le_add le_rfl le

private theorem jointly_iff (hp : Matches P s) (hq : Matches Q t) :
    jointly P Q z ↔ jointly (split s) (split t) z := by
  constructor
  · intro h
    exact jointly_symm (project hq (matches_split t)
      (jointly_symm (project hp (matches_split s) h)))
  · intro h
    exact jointly_symm (project (matches_split t) hq
      (jointly_symm (project (matches_split s) hp h)))

private theorem pair_flat : jointly (split s) (split t) z ↔ Flat s t unitPoint z := by
  constructor
  · rintro ⟨l, u, r, v, w, ⟨p, a, dl, hl, hu⟩, ⟨q, b, dr, hr, hv⟩, hw, h⟩
    have k : Cutoff.Schedule ((a ++ b).map Step.free) w := by
      rw [List.map_append]
      exact free_iff.mpr ⟨_, _, hu, schedule_free_iff.mpr hv, hw⟩
    refine ⟨p, a, q, b, dl, dr, le_trans ?_ h⟩
    simp only [pairPrice, unitPoint, run, one_mul, hl.multiplier, hr.multiplier, total]
    exact add_le_add (add_le_add hl.charge hr.charge)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl k.charge)
        (mul_nonneg (eval l).hT (eval r).hT))
  · rintro ⟨p, a, q, b, dl, dr, h⟩
    obtain ⟨l, hl, _, el⟩ := norm_realizable p
    obtain ⟨r, hr, _, er⟩ := norm_realizable q
    obtain ⟨w, hw, _, ew⟩ := norm_realizable ((a ++ b).map Step.free)
    rw [List.map_append] at hw
    obtain ⟨u, v, hu, hv, hw⟩ := free_iff.mp hw
    refine ⟨l, u, r, v, w, ⟨p, a, dl, hl, hu⟩, ⟨q, b, dr, hr, schedule_free_iff.mp hv⟩, hw, ?_⟩
    simpa only [total, el, er, ew, pairPrice, unitPoint, run, one_mul] using h

/-- The projections are applied successively, never breaking the other side’s
post order. No strictness or generic-position hypothesis on ranks is needed. -/
theorem flat_iff (hp : Matches P s) (hq : Matches Q t) :
    Flat s t unitPoint z ↔ jointly P Q z :=
  (jointly_iff hp hq |>.trans pair_flat).symm

end
end JoinOrder.H2.Forest

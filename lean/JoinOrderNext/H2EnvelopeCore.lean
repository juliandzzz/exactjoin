module

public import JoinOrderNext.H2EnvelopeMonge
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! # Negative affine layers, joint masks and canonical envelopes

The head is the highest rank. Building from the tail thus adds a job at a
time in ascending rank. In a block, `a = c/(1-t) = -1/rank`; equal ranks
are permitted. `s` is the arbitrary pre shift (`c Z` in the application).
`false` and `true` index the two arms. In a mask, `true` means deferred. -/

namespace JoinOrder.H2.Envelope
open Finset
open scoped Classical
noncomputable section

abbrev Point := Bool → ℚ

def Pos (X : Point) : Prop := ∀ i, 0 < X i

def point (i : Bool) (x y : ℚ) : Point := fun j => if i = j then x else y

theorem point_self (i : Bool) (X : Point) : point i (X i) (X (!i)) = X := by
  funext j; cases i <;> cases j <;> rfl

theorem pos_point (i : Bool) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : Pos (point i x y) := by
  intro j; unfold point; split <;> assumption

structure Block where
  arm : Bool
  t : ℚ
  a : ℚ
  s : ℚ
  pos : 0 < t
  lt : t < 1
  apos : 0 < a

def Block.cost (j : Block) : ℚ := (1-j.t)*j.a

/-- Enter an arbitrary multiplier `0 < t < 1` and a positive charge `c`
in ordinary block coordinates. -/
def Block.ofCost (i : Bool) (t c s : ℚ) (ht : 0 < t) (hlt : t < 1) (hc : 0 < c) : Block :=
  ⟨i, t, c / (1-t), s, ht, hlt, div_pos hc (sub_pos.mpr hlt)⟩

theorem Block.cost_ofCost (i : Bool) (t c s : ℚ) (ht : 0 < t) (hlt : t < 1) (hc : 0 < c) :
    (Block.ofCost i t c s ht hlt hc).cost = c := by
  exact mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'

def Block.rank (j : Block) : ℚ := (j.t-1) / j.cost

theorem Block.rank_le (j k : Block) : j.rank ≤ k.rank ↔ j.a ≤ k.a := by
  have form (p : Block) : p.rank = -1 / p.a := by
    have h := (sub_pos.mpr p.lt).ne'
    have g := p.apos.ne'
    unfold rank cost; field_simp; ring
  rw [form, form, div_le_div_iff₀ j.apos k.apos]
  simp

structure Seed where
  lin : Point
  k : ℚ
  pos : 0 < k

structure Plan where
  lin : Point
  mix : ℚ
  word : List Bool

def Plan.price (p : Plan) (X : Point) : ℚ :=
  X false * p.lin false + X true * p.lin true + X false * X true * p.mix

def Plan.affine (p : Plan) (u v : ℚ) : ℚ := u*p.lin false + v*p.lin true + p.mix

/-- The projective point is `(1/Y,1/X,1)`; no closure argument is needed. -/
theorem Plan.projective (p : Plan) {X : Point} (hx : Pos X) :
    p.price X = X false * X true * p.affine (1 / X true) (1 / X false) := by
  have h₀ := (hx false).ne'
  have h₁ := (hx true).ne'
  unfold price affine; field_simp

theorem Plan.price_at (p : Plan) (X : Point) (i : Bool) :
    p.price X = X i * p.lin i + X (!i) * p.lin (!i) + X i * X (!i) * p.mix := by
  cases i <;> simp [price]; ring

variable (d : Seed)

def mass : List Block → ℚ
  | [] => d.k
  | j :: js => j.t * mass js

theorem mass_pos (js : List Block) : 0 < mass d js := by
  induction js with
  | nil => exact d.pos
  | cons j js ih => exact mul_pos j.pos ih

def move (j : Block) (b : Bool) (X : Point) : Point :=
  fun i => if b = false ∧ j.arm = i then j.t * X i else X i

theorem pos_move (j : Block) (b : Bool) {X : Point} (hx : Pos X) : Pos (move j b X) := by
  intro i; unfold move; split
  · exact mul_pos j.pos (hx _)
  · exact hx _

def push (j : Block) (k : ℚ) (b : Bool) (p : Plan) : Plan where
  lin i := if b = false ∧ j.arm = i then j.t * p.lin i + j.s else p.lin i
  mix := if b then p.mix + k * j.cost else j.t * p.mix
  word := b :: p.word

theorem price_push (j : Block) (k : ℚ) (b : Bool) (p : Plan) (X : Point) :
    (push j k b p).price X = p.price (move j b X) +
      if b then k * j.cost * X false * X true else j.s * X j.arm := by
  cases b <;> cases h : j.arm <;> simp [Plan.price, push, move, h] <;> ring

def seedPlan : Plan := ⟨d.lin, d.k, []⟩

def extend (j : Block) (k : ℚ) (C : Finset Plan) : Finset Plan :=
  C.image (push j k false) ∪ C.image (push j k true)

theorem mem_extend {j : Block} {k : ℚ} {C : Finset Plan} {q : Plan} :
    q ∈ extend j k C ↔ ∃ b p, p ∈ C ∧ push j k b p = q := by
  simp only [extend, mem_union, mem_image, Bool.exists_bool]

/-- The complete unpruned family (every joint Boolean word). -/
def full : List Block → Finset Plan
  | [] => {seedPlan d}
  | j :: js => extend j (mass d js) (full js)

/-- Compare the two optimal continuations. The more significant bit wins a tie. -/
def defer (j : Block) (k : ℚ) (W : Point → Plan) (X : Point) : Bool :=
  decide ((push j k true (W (move j true X))).price X ≤
    (push j k false (W (move j false X))).price X)

def win : List Block → Point → Plan
  | [], _ => seedPlan d
  | j :: js, X =>
    let b := defer j (mass d js) (win js) X
    push j (mass d js) b (win js (move j b X))

def bit (j : Block) (js : List Block) (X : Point) : Bool :=
  defer j (mass d js) (win d js) X

theorem win_cons (j : Block) (js : List Block) (X : Point) :
    win d (j :: js) X = push j (mass d js) (bit d j js X)
      (win d js (move j (bit d j js X) X)) := rfl

theorem win_mem (js : List Block) (X : Point) : win d js X ∈ full d js := by
  induction js generalizing X with
  | nil => exact mem_singleton_self _
  | cons j js ih =>
    rw [win_cons, full]
    exact mem_extend.mpr ⟨_, _, ih _, rfl⟩

/-- Minimum value first; among equal costs use the largest high-first word. -/
def Beats (X : Point) (p q : Plan) : Prop :=
  p.price X ≤ q.price X ∧ (q.price X ≤ p.price X → q.word ≤ p.word)

/-- The projective comparison preserves the tie rule as well as the value order. -/
theorem beats_projective {X : Point} (hx : Pos X) (p q : Plan) :
    Beats X p q ↔
    let u := 1 / X true
    let v := 1 / X false
    p.affine u v ≤ q.affine u v ∧ (q.affine u v ≤ p.affine u v → q.word ≤ p.word) := by
  have h := mul_pos (hx false) (hx true)
  unfold Beats; rw [p.projective hx, q.projective hx,
    mul_le_mul_iff_right₀ h, mul_le_mul_iff_right₀ h]

private theorem Beats.trans {X : Point} {p q r : Plan} (h : Beats X p q) (g : Beats X q r) :
    Beats X p r :=
  ⟨h.1.trans g.1, fun l => (g.2 (l.trans h.1)).trans (h.2 (g.1.trans l))⟩

private theorem Beats.push {j : Block} {b : Bool} {X : Point} {p q : Plan} (k : ℚ)
    (h : Beats (move j b X) p q) : Beats X (push j k b p) (push j k b q) := by
  unfold Beats; rw [price_push, price_push, add_le_add_iff_right, add_le_add_iff_right]
  exact ⟨h.1, fun l => List.cons_le_cons b (h.2 l)⟩

private theorem bit_beats (j : Block) (js : List Block) (X : Point) (b : Bool) :
    Beats X (win d (j :: js) X) (push j (mass d js) b (win d js (move j b X))) := by
  rw [win_cons]
  cases e : bit d j js X <;> cases b
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  · simp only [bit, defer, decide_eq_false_iff_not] at e
    exact ⟨(lt_of_not_ge e).le, fun h => (e h).elim⟩
  · simp only [bit, defer, decide_eq_true_eq] at e
    exact ⟨e, fun _ => le_of_lt (List.Lex.rel (by decide : false < true))⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩

theorem win_beats (js : List Block) (X : Point) :
    ∀ q ∈ full d js, Beats X (win d js X) q := by
  induction js generalizing X with
  | nil =>
    intro q h; rw [full, mem_singleton] at h; subst q
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | cons j js ih =>
    intro q h; rw [full] at h
    obtain ⟨b, p, hp, rfl⟩ := mem_extend.mp h
    exact (bit_beats d j js X b).trans ((ih (move j b X) _ hp).push _)

/-- The separate masks represented by a joint high-first word. -/
def armWord (i : Bool) : List Block → List Bool → List Bool
  | j :: js, b :: w => if j.arm = i then b :: armWord i js w else armWord i js w
  | _, _ => []

def armLen (i : Bool) : List Block → ℕ
  | [] => 0
  | j :: js => if j.arm = i then armLen i js + 1 else armLen i js

theorem arm_length (js : List Block) (i : Bool) :
    ∀ p ∈ full d js, (armWord i js p.word).length = armLen i js := by
  induction js with
  | nil => simp [full, armWord, armLen]
  | cons j js ih =>
    intro p hp; rw [full] at hp
    obtain ⟨b, q, hq, rfl⟩ := mem_extend.mp hp
    by_cases h : j.arm = i <;> simp [armWord, armLen, h, push, ih _ hq]

theorem arms_injective (js : List Block) {p q : Plan} (hp : p ∈ full d js) (hq : q ∈ full d js)
    (h : ∀ i, armWord i js p.word = armWord i js q.word) : p = q := by
  induction js generalizing p q with
  | nil => simp [full] at hp hq; exact hp.trans hq.symm
  | cons j js ih =>
    rw [full] at hp hq
    obtain ⟨b, p, hp₀, rfl⟩ := mem_extend.mp hp
    obtain ⟨c, q, hq₀, rfl⟩ := mem_extend.mp hq
    have e := h j.arm
    simp only [push, armWord, ↓reduceIte, List.cons.injEq] at e
    have eq : p = q := ih hp₀ hq₀ (by
      intro i; by_cases hi : j.arm = i
      · subst i; exact e.2
      · simpa [push, armWord, hi] using h i)
    rw [e.1, eq]

/-- No feasibility constraints couple the two input masks: every pair of
the specified lengths occurs, exactly once, in the unpruned family. -/
theorem full_arms (js : List Block) (w : Bool → List Bool)
    (len : ∀ i, (w i).length = armLen i js) :
    ∃! p, p ∈ full d js ∧ ∀ i, armWord i js p.word = w i := by
  suffices ∃ p ∈ full d js, ∀ i, armWord i js p.word = w i by
    obtain ⟨p, hp, wh⟩ := this
    exact ⟨p, ⟨hp, wh⟩, fun q h => arms_injective d js h.1 hp
      (fun i => (h.2 i).trans (wh i).symm)⟩
  induction js generalizing w with
  | nil =>
    refine ⟨seedPlan d, mem_singleton_self _, fun i => ?_⟩
    exact (List.length_eq_zero_iff.mp (len i)).symm
  | cons j js ih =>
    let u : Bool → List Bool := fun i => if j.arm = i then (w i).tail else w i
    have h : ∀ i, (u i).length = armLen i js := by
      intro i; by_cases e : j.arm = i <;> simp [u, len, armLen, e]
    obtain ⟨p, hp, wh⟩ := ih u h
    have ne : w j.arm ≠ [] := by
      intro e; have hlen := len j.arm; simp [e, armLen] at hlen
    refine ⟨push j (mass d js) ((w j.arm).head ne) p, ?_, ?_⟩
    · rw [full]; exact mem_extend.mpr ⟨_, _, hp, rfl⟩
    · intro i; by_cases e : j.arm = i
      · subst i; simp [armWord, push, wh, u]
      · simp [armWord, push, e, wh, u]

/-- Exact, existential lower-envelope pruning of an arbitrary candidate set. -/
def compress (C : Finset Plan) : Finset Plan :=
  C.filter fun p => ∃ X, Pos X ∧ ∀ q ∈ C, Beats X p q

/-- Pruning reduces to one feasibility test per candidate in two positive
rational variables. A rival with larger word imposes a strict inequality. -/
theorem mem_compress_projective (C : Finset Plan) (p : Plan) :
    p ∈ compress C ↔ p ∈ C ∧ ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ ∀ q ∈ C,
      p.affine u v ≤ q.affine u v ∧ (q.affine u v ≤ p.affine u v → q.word ≤ p.word) := by
  rw [compress, mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨X, hx, h⟩
    exact ⟨_, _, one_div_pos.mpr (hx true), one_div_pos.mpr (hx false),
      fun q hq => (beats_projective hx p q).mp (h q hq)⟩
  · rintro ⟨u, v, hu, hv, h⟩
    have hx := pos_point false (one_div_pos.mpr hv) (one_div_pos.mpr hu)
    refine ⟨_, hx, fun q hq => (beats_projective hx p q).mpr ?_⟩
    simpa [point] using h q hq

def envelope (js : List Block) : Finset Plan := compress (full d js)

private theorem compress_correct {js : List Block} {C : Finset Plan}
    (sub : C ⊆ full d js) (keep : ∀ X, Pos X → win d js X ∈ C) (p : Plan) :
    p ∈ compress C ↔ ∃ X, Pos X ∧ win d js X = p := by
  rw [compress, mem_filter]
  constructor
  · rintro ⟨hp, X, hx, h⟩
    have f := win_beats d js X p (sub hp)
    have g := h _ (keep X hx)
    have e := le_antisymm (g.2 f.1) (f.2 g.1)
    exact ⟨X, hx, arms_injective d js (win_mem d js X) (sub hp) (fun _ => by rw [e])⟩
  · rintro ⟨X, hx, rfl⟩
    exact ⟨keep X hx, X, hx, fun q hq => win_beats d js X q (sub hq)⟩

theorem mem_envelope (js : List Block) (p : Plan) :
    p ∈ envelope d js ↔ ∃ X, Pos X ∧ win d js X = p :=
  compress_correct d (fun _ h => h) (fun X _ => win_mem d js X) p

theorem envelope_subset (js : List Block) : envelope d js ⊆ full d js := filter_subset _ _

theorem envelope_cover (js : List Block) {X : Point} (hx : Pos X) :
    ∃ p ∈ envelope d js, ∀ q ∈ full d js, Beats X p q :=
  ⟨win d js X, (mem_envelope d js _).mpr ⟨X, hx, rfl⟩, win_beats d js X⟩

theorem envelope_nil : envelope d [] = {seedPlan d} := by
  ext p; rw [mem_envelope, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨fun _ => 1, fun _ => zero_lt_one, h.symm⟩⟩

/-- The filter is local to the extended surviving set, not to the full family. -/
theorem envelope_cons (j : Block) (js : List Block) :
    envelope d (j :: js) = compress (extend j (mass d js) (envelope d js)) := by
  ext p; rw [mem_envelope, compress_correct d (js := j :: js)]
  · intro q h
    obtain ⟨b, r, hr, rfl⟩ := mem_extend.mp h
    rw [full]; exact mem_extend.mpr ⟨b, r, envelope_subset d js hr, rfl⟩
  · intro X hx
    rw [win_cons]
    exact mem_extend.mpr ⟨_, _, (mem_envelope d js _).mpr ⟨_, pos_move _ _ hx, rfl⟩, rfl⟩

end
end JoinOrder.H2.Envelope

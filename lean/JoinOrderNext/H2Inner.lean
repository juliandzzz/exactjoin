import JoinOrderNext.H2InnerStep

/-! # Compiling two negative tapes into an exact affine envelope

A scan picks a maximal free occurrence (ties go to the leftmost occurrence
on the leftmost arm). Delete that one occurrence and compile the smaller
pair. The returned data are independent of the two prices and of the bound. -/

namespace JoinOrder.H2.Cutoff
noncomputable section
variable {A : Type*} {s t P S : Tape A} {a : Block A} {r : ℚ}

namespace Inner

structure Compiled (s t : Tape A) where
  seed : Envelope.Seed
  jobs : List Envelope.Block
  ranked : Envelope.Ranked jobs
  base : ∀ i, 0 ≤ seed.lin i
  shifts : ∀ j ∈ jobs, 0 ≤ j.s
  length_le : jobs.length ≤ s.length + t.length
  mass : Envelope.mass seed jobs = (run s).T * (run t).T
  prices : ∀ X, Envelope.Pos X → ∀ z, Flat s t X z ↔ ∃ p ∈ Envelope.full seed jobs, p.price X ≤ z
  bounded : ∀ r, Light r s → Light r t → ∀ j ∈ jobs, j.rank ≤ r

private def Fixed (s : Tape A) := ∀ b, Step.free b ∉ s

private theorem fixed_divide (h : Fixed s) {p : Tape A} {u : List (Block A)} :
    Divide s p u ↔ p = s ∧ u = [] := by
  constructor
  · intro d
    induction d with
    | nil => exact ⟨rfl, rfl⟩
    | path b _ ih =>
      obtain ⟨rfl, rfl⟩ := ih (fun c m => h c (List.mem_cons_of_mem _ m))
      exact ⟨rfl, rfl⟩
    | pre b _ | post b _ => exact (h b List.mem_cons_self).elim
  · rintro ⟨rfl, rfl⟩
    induction p with
    | nil => exact .nil
    | cons e s ih =>
      cases e with
      | path b => exact .path b (ih (fun c m => h c (List.mem_cons_of_mem _ m)))
      | free b => exact (h b List.mem_cons_self).elim

private def base (hs : Fixed s) (ht : Fixed t) : Compiled s t where
  seed := ⟨Envelope.point false (run s).C (run t).C, (run s).T * (run t).T,
    mul_pos (run_pos s) (run_pos t)⟩
  jobs := []
  ranked := .nil
  base i := by cases i; exact (run s).hC; exact (run t).hC
  shifts := by simp
  length_le := Nat.zero_le _
  mass := rfl
  prices X _ z := by
    simp [Flat, fixed_divide hs, fixed_divide ht, Envelope.full, Envelope.seedPlan,
      Envelope.Plan.price, Envelope.point, pairPrice, run, eval]
    ring_nf
  bounded := by simp

private theorem extend_iff (d : Envelope.Seed) (js : List Envelope.Block) (j : Envelope.Block)
    (X : Envelope.Point) (z : ℚ) :
    (∃ p ∈ Envelope.full d (j :: js), p.price X ≤ z) ↔
    ∃ b, ∃ p ∈ Envelope.full d js, p.price (Envelope.move j b X) ≤
      z - if b then Envelope.mass d js * j.cost * X false * X true else j.s * X j.arm := by
  rw [Envelope.full]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨b, q, hq, rfl⟩ := Envelope.mem_extend.mp hp
    exact ⟨b, q, hq, by rw [le_sub_iff_add_le, ← Envelope.price_push]; exact h⟩
  · rintro ⟨b, p, hp, h⟩
    exact ⟨_, Envelope.mem_extend.mpr ⟨b, p, hp, rfl⟩, by
      rw [Envelope.price_push, ← le_sub_iff_add_le]; exact h⟩

private theorem light_side (i : Bool) :
    Light r (side i s t) ∧ Light r (side i t s) ↔ Light r s ∧ Light r t := by
  cases i
  · rfl
  · exact and_comm

private def add (i : Bool) (ha : rank a < 0) (hl : Light (rank a) (P ++ S))
    (ht : Light (rank a) t) (old : Compiled (side i (P ++ S) t) (side i t (P ++ S))) :
    Compiled (side i (P ++ .free a :: S) t) (side i t (P ++ .free a :: S)) := by
  have h := insert ha hl
  let j := block i P a S h.1
  have hj : j.rank = rank a := by
    unfold j block Envelope.Block.rank
    rw [Envelope.Block.cost_ofCost]
    rfl
  have light := (light_side i).mpr ⟨hl, ht⟩
  have less := old.bounded _ light.1 light.2
  refine ⟨old.seed, j :: old.jobs, ?_, old.base, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Envelope.ranked_iff, List.pairwise_cons, hj, ← Envelope.ranked_iff]
    exact ⟨less, old.ranked⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | m
    · exact h.2.1
    · exact old.shifts _ m
  · have len := old.length_le
    cases i <;> simp [side] at len ⊢ <;> omega
  · rw [Envelope.mass, old.mass]
    have mass := h.2.2.1
    change a.t * _ = _
    cases i <;> simp [side, mass] <;> ring
  · intro X hx z
    rw [extend_iff, old.mass]
    refine (step i ha hl ht hx).trans ?_
    exact exists_congr fun b => old.prices _ (Envelope.pos_move j b hx) _
  · intro r hs ht k hk
    have hactive := ((light_side i).mp ⟨hs, ht⟩).1
    have hr : rank a ≤ r := hactive _ (List.mem_append_right _ List.mem_cons_self)
    rcases List.mem_cons.mp hk with rfl | m
    · exact hj.le.trans hr
    · exact (less _ m).trans hr

private theorem relax (h : Light r s) {r' : ℚ} (e : r ≤ r') : Light r' s := by
  intro x m
  cases x with
  | path _ => trivial
  | free b => exact (show rank b ≤ r from h _ m).trans e

private theorem any_light (h : Fixed s) : Light r s := by
  intro x m
  cases x with
  | path _ => trivial
  | free b => exact (h b m).elim

private theorem light_cons {e : Step A} (small : Small r e) (h : Light r s) : Light r (e :: s) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact small
  · exact h x m

private inductive Peak (s : Tape A) where
  | fixed (h : Fixed s)
  | hit (p : Tape A) (b : Block A) (q : Tape A) (eq : s = p ++ .free b :: q) (h : Light (rank b) s)

private def scan : (s : Tape A) → Peak s
  | [] => .fixed (by simp [Fixed])
  | .path b :: s =>
    match scan s with
    | .fixed h => .fixed (by simpa [Fixed] using h)
    | .hit p a q e h => .hit (.path b :: p) a q (by rw [e]; rfl) (light_cons trivial h)
  | .free b :: s =>
    let first (h : Light (rank b) s) : Peak (.free b :: s) :=
      .hit [] b s rfl (light_cons le_rfl h)
    match scan s with
    | .fixed h => first (any_light h)
    | .hit p a q e h =>
      if lt : rank b < rank a then
        .hit (.free b :: p) a q (by rw [e]; rfl) (light_cons lt.le h)
      else first (relax h (not_lt.mp lt))

private def Neg (s : Tape A) := ∀ b, Step.free b ∈ s → rank b < 0

private def solve (n : ℕ) (len : s.length + t.length ≤ n) (hs : Neg s) (ht : Neg t) :
    Compiled s t := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    let go (i : Bool) {P S u : Tape A} {a : Block A}
        (size : (P ++ .free a :: S).length + u.length ≤ n)
        (active : Neg (P ++ .free a :: S)) (other : Neg u)
        (hl : Light (rank a) (P ++ .free a :: S)) (hu : Light (rank a) u) :
        Compiled (side i (P ++ .free a :: S) u) (side i u (P ++ .free a :: S)) := by
      have sub : P ++ S ⊆ P ++ Step.free a :: S := by
        intro e m
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
      have ha := active a (List.mem_append_right _ List.mem_cons_self)
      have small : Neg (P ++ S) := fun b m => active b (sub m)
      have lt : (P ++ S).length + u.length < n := by simp at size ⊢; omega
      apply add i ha (fun _ m => hl _ (sub m)) hu
      cases i with
      | false => exact ih _ lt le_rfl small other
      | true => exact ih _ lt (Nat.add_comm _ _).le other small
    cases scan s with
    | fixed fs =>
      cases scan t with
      | fixed ft => exact base fs ft
      | hit p b q e h =>
        subst t
        exact go true (by omega) ht hs h (any_light fs)
    | hit p a q e h =>
      subst s
      cases scan t with
      | fixed ft => exact go false len hs ht h (any_light ft)
      | hit w b v e k =>
        subst t
        by_cases le : rank b ≤ rank a
        · exact go false len hs ht h (relax k le)
        · exact go true (by omega) ht hs k (relax h (le_of_not_ge le))

/-- The compiler reads only the two input tapes. Seed coefficients are the
mandatory path charges and mass; shifts are ungated normalization differences. -/
def compile (hs : ∀ b, Step.free b ∈ s → rank b < 0) (ht : ∀ b, Step.free b ∈ t → rank b < 0) :
    Compiled s t := solve _ le_rfl hs ht

end Inner

/-- Simultaneous threshold equivalence at every positive pair of scales. -/
theorem inner_envelope (hs : ∀ b, Step.free b ∈ s → rank b < 0)
    (ht : ∀ b, Step.free b ∈ t → rank b < 0) :
    ∃ (d : Envelope.Seed) (js : List Envelope.Block), Envelope.Ranked js ∧
      (∀ i, 0 ≤ d.lin i) ∧ (∀ j ∈ js, 0 ≤ j.s) ∧ js.length ≤ s.length + t.length ∧
      Envelope.mass d js = (run s).T * (run t).T ∧
      ∀ X, Envelope.Pos X → ∀ z, Flat s t X z ↔ ∃ p ∈ Envelope.full d js, p.price X ≤ z := by
  let c := Inner.compile hs ht
  exact ⟨c.seed, c.jobs, c.ranked, c.base, c.shifts, c.length_le, c.mass, c.prices⟩

end
end JoinOrder.H2.Cutoff

import JoinOrderNext.H2FlatLaws
import JoinOrderNext.H2InnerGate

/-! # Elimination of a maximal negative free occurrence

Fix the opposite partition, optimize through its gate, and then quantify over
partitions again. The pre and post offsets are independent of that partition,
because the post payment uses the total multiplier of both tapes. -/

namespace JoinOrder.H2.Cutoff.Inner
open Spine
noncomputable section

variable {A : Type*} {s t q P S : Tape A} {a : Block A} {v : List (Block A)}
  {x y z r : ℚ}

private def gate (q : Tape A) (hy : 0 < y) : Block A where
  t := y * (run q).T
  c := y * (run q).T
  pos := mul_pos hy (run_pos q)
  cost := mul_pos hy (run_pos q)
  word := []

private theorem project (s t : Tape A) (hx : 0 < x) (hy : 0 < y) :
    Flat s t (Envelope.point false x y) z ↔ ∃ q v, Divide t q v ∧
      y * (run q).C + x * (run (s ++ .path (gate q hy) :: v.map Step.free)).C ≤ z := by
  have price (p q : Tape A) (u v : List (Block A)) :
      pairPrice p q u v (Envelope.point false x y) = y * (run q).C +
        x * (run p * (affine (gate q hy) * run ((u ++ v).map Step.free))).C := by
    simp [pairPrice, Envelope.point, AffOp.mul_C, affine, gate]
    ring
  constructor
  · rintro ⟨p, u, q, v, hp, hq, h⟩
    rw [price] at h
    exact ⟨q, v, hq, (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hp.gate_le (gate q hy) v) hx.le)).trans h⟩
  · rintro ⟨q, v, hq, h⟩
    obtain ⟨p, u, hp, e⟩ := run_gate s (gate q hy) v
    exact ⟨p, u, q, v, hp, hq, by rw [price, e]; exact h⟩

private theorem pending_light (ht : Light r t) (hq : Divide t q v) :
    Light r (v.map Step.free) := by
  induction hq with
  | nil => simp [Light]
  | path _ _ ih | pre _ _ ih => exact ih ht.tail
  | post b _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact ht _ List.mem_cons_self
    · exact ih ht.tail e m

private theorem left_step (ha : rank a < 0) (hl : Light (rank a) (P ++ S))
    (ht : Light (rank a) t) (hx : 0 < x) (hy : 0 < y) :
    Flat (P ++ .free a :: S) t (Envelope.point false x y) z ↔
    Flat (P ++ S) t (Envelope.point false (a.t * x) y) (z - shift P a S * x) ∨
    Flat (P ++ S) t (Envelope.point false x y)
      (z - (run (P ++ S)).T * (run t).T * a.c * x * y) := by
  rw [project _ _ hx hy, project _ _ (mul_pos a.pos hx) hy, project _ _ hx hy]
  simp only [← exists_or, ← and_or_left]
  refine exists_congr fun q => exists_congr fun v => and_congr_right fun hq => ?_
  have free : ∀ e ∈ v.map Step.free, ∃ b, e = Step.free b := by
    intro e m
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    exact ⟨b, rfl⟩
  have h := (insert ha hl).2.2.2 (gate q hy) _ free (pending_light ht hq)
  have mass : (run (P ++ S ++ .path (gate q hy) :: v.map Step.free)).T =
      (run (P ++ S)).T * (run t).T * y := by
    rw [run_append_T, hq.mass]
    simp only [run, norm_cons, Step.act, eval_pool, AffOp.mul_T, affine, gate]
    ring
  rw [List.append_assoc] at mass
  simp only [List.append_assoc, List.cons_append, h, mass, mul_min_of_nonneg _ _ hx.le,
    ← min_add_add_left, min_le_iff, le_sub_iff_add_le]
  apply or_congr <;> apply iff_of_eq <;> congr 1 <;> ring

/-- Put the active tape in the slot chosen by the arm bit. -/
def side (i : Bool) (s t : Tape A) := if i then t else s

private theorem orient (i : Bool) (X : Envelope.Point) :
    Flat (side i s t) (side i t s) X z ↔ Flat s t (Envelope.point false (X i) (X (!i))) z := by
  cases i with
  | false => rw [Envelope.point_self]; rfl
  | true =>
    have e (p q : Tape A) (u v : List (Block A)) :
        pairPrice q p v u X = pairPrice p q u v (Envelope.point false (X true) (X false)) := by
      rw [pairPrice, pairPrice, run_free_perm (List.perm_append_comm (l₁ := v) (l₂ := u))]
      simp [Envelope.point]
      ring
    constructor
    · rintro ⟨q, v, p, u, hq, hp, h⟩
      rw [e] at h
      exact ⟨p, u, q, v, hp, hq, h⟩
    · rintro ⟨p, u, q, v, hp, hq, h⟩
      exact ⟨q, v, p, u, hq, hp, by rw [e]; exact h⟩

/-- Encode a single free occurrence. No step depends on the price point. -/
def block (i : Bool) (P : Tape A) (a : Block A) (S : Tape A) (h : a.t < 1) : Envelope.Block :=
  Envelope.Block.ofCost i a.t a.c (shift P a S) a.pos h a.cost

/-- Both branches reduce to the same smaller instance at positive price points. -/
theorem step (i : Bool) (ha : rank a < 0) (hl : Light (rank a) (P ++ S))
    (ht : Light (rank a) t) {X : Envelope.Point} (hx : Envelope.Pos X) :
    let j := block i P a S (insert ha hl).1
    let k := (run (side i (P ++ S) t)).T * (run (side i t (P ++ S))).T
    Flat (side i (P ++ .free a :: S) t) (side i t (P ++ .free a :: S)) X z ↔
    ∃ b, Flat (side i (P ++ S) t) (side i t (P ++ S)) (Envelope.move j b X)
      (z - if b then k * j.cost * X false * X true else j.s * X j.arm) := by
  dsimp only
  rw [orient, left_step ha hl ht (hx i) (hx (!i)), Bool.exists_bool, orient, orient]
  rw [block, Envelope.Block.cost_ofCost]
  cases i <;> simp [Envelope.move, Envelope.Block.ofCost, side, mul_left_comm, mul_comm]

end
end JoinOrder.H2.Cutoff.Inner

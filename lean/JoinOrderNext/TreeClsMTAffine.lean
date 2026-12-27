module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed maximum-touch derivations

The structural grammar supplies the dummy partition, local constants, and length and
prefix-sum cost of each word. `Derives` retains exactly the calls and substitutions needed
to evaluate a fixed derivation. Its natural-number index counts the joins charged here,
excluding the preparations of the input ports. No sign hypothesis on charges is needed.
-/

namespace JoinOrder.TreeClsMT.Affine

open Finset

variable {V : Type*}

/-- The terminal parameter is separate; only the active dummy coordinates are inspected. -/
abbrev Cost (V : Type*) := ℚ → (V → ℚ) → ℚ

/-- Common suffix cost on the output of the low part. -/
def toll (J : Finset V) (D₀ s : ℚ) (k : ℕ) (B : ℚ) (A : V → ℚ) : ℚ :=
  s + k * (B + D₀ + ∑ j ∈ J, A j)

/-- Arithmetic semantics of the bases and the C/P rules. `I` and `O` are the inside and
outside dummy sets. In C, `q` includes the entering edge but `a` does not. -/
inductive Derives [DecidableEq V] : Finset V → ℕ → Cost V → Prop
  | word (k : ℕ) (s : ℚ) : Derives ∅ k (fun B _ => s + k * B)
  | dummy (i : V) : Derives {i} 1 (fun B A => B + A i)
  | tail {J : Finset V} {n : ℕ} {X : Cost V} (D₀ s : ℚ) (hx : Derives J n X) :
      Derives J (n + 1) (fun B A => X B A + toll J D₀ s 1 B A)
  | collapse {I O : Finset V} {nx nz : ℕ} {X Z : Cost V}
      (i : V) (a q DX D₀ s : ℚ) (k : ℕ) (h : Disjoint I O) (hi : i ∉ O)
      (hx : Derives I nx X) (hz : Derives (insert i O) nz Z) :
      Derives (I ∪ O) (nx + nz + k) (fun B A =>
        X a A + Z B (Function.update A i (q + DX + ∑ j ∈ I, A j)) + toll (I ∪ O) D₀ s k B A)
  | postpone {I O : Finset V} {nx nz : ℕ} {X Z : Cost V}
      (DZ D₀ s : ℚ) (k : ℕ) (h : Disjoint I O)
      (hx : Derives I nx X) (hz : Derives O nz Z) :
      Derives (I ∪ O) (nx + nz + k) (fun B A =>
        Z B A + X (B + DZ + ∑ j ∈ O, A j) A + toll (I ∪ O) D₀ s k B A)

/-- Intercept, terminal slope, and dummy slopes (read only on the current dummy set). -/
structure Form (V : Type*) where
  u : ℚ
  d : ℕ
  p : V → ℕ

namespace Form

def eval (f : Form V) (J : Finset V) (B : ℚ) (A : V → ℚ) : ℚ :=
  f.u + f.d * B + ∑ j ∈ J, f.p j * A j

def Bounded (f : Form V) (J : Finset V) (n : ℕ) : Prop :=
  f.d ≤ n ∧ ∀ j ∈ J, f.p j ≤ n

def tail (f : Form V) (D₀ s : ℚ) (k : ℕ) : Form V :=
  ⟨f.u + (s + k * D₀), f.d + k, fun j => f.p j + k⟩

theorem eval_tail (f : Form V) (J : Finset V) (D₀ s : ℚ) (k : ℕ) (B : ℚ) (A : V → ℚ) :
    (f.tail D₀ s k).eval J B A = f.eval J B A + toll J D₀ s k B A := by
  simp only [tail, eval, toll, Nat.cast_add, add_mul, sum_add_distrib, ← mul_sum]
  ring

theorem Bounded.tail {f : Form V} {J : Finset V} {n : ℕ} (hf : f.Bounded J n)
    (D₀ s : ℚ) (k : ℕ) : (f.tail D₀ s k).Bounded J (n + k) :=
  ⟨Nat.add_le_add_right hf.1 k, fun j hj => Nat.add_le_add_right (hf.2 j hj) k⟩

variable [DecidableEq V] {I O : Finset V} {nx nz : ℕ} {x z : Form V}

def collapse (x z : Form V) (I : Finset V) (i : V) (a q DX : ℚ) : Form V :=
  ⟨x.u + x.d * a + z.u + z.p i * (q + DX), z.d,
    fun j => if j ∈ I then x.p j + z.p i else z.p j⟩

def postpone (x z : Form V) (I : Finset V) (DZ : ℚ) : Form V :=
  ⟨z.u + x.u + x.d * DZ, z.d + x.d,
    fun j => if j ∈ I then x.p j else z.p j + x.d⟩

private theorem sum_split (h : Disjoint I O) (p r : V → ℕ) (A : V → ℚ) :
    (∑ j ∈ I ∪ O, ((if j ∈ I then p j else r j : ℕ) : ℚ) * A j) =
      (∑ j ∈ I, p j * A j) + ∑ j ∈ O, r j * A j := by
  rw [sum_union h]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j hj => by rw [ite_eq_left hj])
    (sum_congr rfl fun j hj => by rw [ite_eq_right (disjoint_left.mp h.symm hj)])

theorem eval_collapse (x z : Form V) (i : V) (a q DX : ℚ) (h : Disjoint I O) (hi : i ∉ O)
    (B : ℚ) (A : V → ℚ) :
    (x.collapse z I i a q DX).eval (I ∪ O) B A =
      x.eval I a A + z.eval (insert i O) B (Function.update A i (q + DX + ∑ j ∈ I, A j)) := by
  have unchanged (v : ℚ) : (∑ j ∈ O, z.p j * Function.update A i v j) =
      ∑ j ∈ O, z.p j * A j := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  unfold eval collapse
  rw [sum_split h (fun j => x.p j + z.p i) z.p, sum_insert hi, Function.update_self,
    unchanged]
  simp only [Nat.cast_add, add_mul, sum_add_distrib, ← mul_sum]
  ring

theorem eval_postpone (x z : Form V) (DZ : ℚ) (h : Disjoint I O) (B : ℚ) (A : V → ℚ) :
    (x.postpone z I DZ).eval (I ∪ O) B A =
      z.eval O B A + x.eval I (B + DZ + ∑ j ∈ O, A j) A := by
  unfold eval postpone
  rw [sum_split h x.p (fun j => z.p j + x.d)]
  simp only [Nat.cast_add, add_mul, sum_add_distrib, ← mul_sum]
  ring

theorem Bounded.collapse {i : V} (hx : x.Bounded I nx) (hz : z.Bounded (insert i O) nz)
    (a q DX : ℚ) : (x.collapse z I i a q DX).Bounded (I ∪ O) (nx + nz) := by
  refine ⟨hz.1.trans (Nat.le_add_left _ _), fun j hj => ?_⟩
  change (if j ∈ I then x.p j + z.p i else z.p j) ≤ nx + nz
  split
  · rename_i h
    exact Nat.add_le_add (hx.2 j h) (hz.2 i (mem_insert_self ..))
  · rename_i h
    exact (hz.2 j (mem_insert_of_mem ((mem_union.mp hj).resolve_left h))).trans
      (Nat.le_add_left _ _)

theorem Bounded.postpone (hx : x.Bounded I nx) (hz : z.Bounded O nz) (DZ : ℚ) :
    (x.postpone z I DZ).Bounded (I ∪ O) (nx + nz) := by
  refine ⟨?_, fun j hj => ?_⟩
  · exact (Nat.add_le_add hz.1 hx.1).trans_eq (Nat.add_comm nz nx)
  change (if j ∈ I then x.p j else z.p j + x.d) ≤ nx + nz
  split
  · rename_i h
    exact (hx.2 j h).trans (Nat.le_add_right _ _)
  · rename_i h
    exact (Nat.add_le_add (hz.2 j ((mem_union.mp hj).resolve_left h)) hx.1).trans_eq
      (Nat.add_comm nz nx)

end Form

/-- Every signed derivation has one affine representation valid simultaneously on all
port assignments, with each slope between zero and the number of charged joins. -/
theorem Derives.affine [DecidableEq V] {J : Finset V} {n : ℕ} {F : Cost V}
    (h : Derives J n F) : ∃ f : Form V, f.Bounded J n ∧ ∀ B A, F B A = f.eval J B A := by
  induction h with
  | word k s =>
    exact ⟨⟨s, k, fun _ => 0⟩, by simp [Form.Bounded], by simp [Form.eval]⟩
  | dummy i =>
    exact ⟨⟨0, 1, fun _ => 1⟩, by simp [Form.Bounded], by simp [Form.eval]⟩
  | tail D₀ s _ ih =>
    obtain ⟨x, bx, ex⟩ := ih
    refine ⟨x.tail D₀ s 1, bx.tail D₀ s 1, ?_⟩
    intro B A
    rw [Form.eval_tail, ← ex]
  | @collapse I O nx nz X Z i a q DX D₀ s k h hi _ _ ihx ihz =>
    obtain ⟨x, bx, ex⟩ := ihx
    obtain ⟨z, bz, ez⟩ := ihz
    refine ⟨(x.collapse z I i a q DX).tail D₀ s k, (bx.collapse bz a q DX).tail D₀ s k, ?_⟩
    intro B A
    rw [Form.eval_tail, Form.eval_collapse x z i a q DX h hi, ← ex, ← ez]
  | @postpone I O nx nz X Z DZ D₀ s k h _ _ ihx ihz =>
    obtain ⟨x, bx, ex⟩ := ihx
    obtain ⟨z, bz, ez⟩ := ihz
    refine ⟨(x.postpone z I DZ).tail D₀ s k, (bx.postpone bz DZ).tail D₀ s k, ?_⟩
    intro B A
    rw [Form.eval_tail, Form.eval_postpone x z DZ h, ← ex, ← ez]

/-- Coordinates outside `J` are deliberately not part of the pruning key. -/
def Form.slopes (f : Form V) (J : Finset V) : ℕ × (↥J → ℕ) :=
  (f.d, fun j => f.p j)

variable {α : Type*} {J : Finset V} {n N c : ℕ} {f : α → Form V} {S R : Finset α}

theorem Form.eval_le_of_slopes {x y : Form V} (hs : x.slopes J = y.slopes J) (hu : x.u ≤ y.u)
    (B : ℚ) (A : V → ℚ) : x.eval J B A ≤ y.eval J B A := by
  have hd : x.d = y.d := congrArg Prod.fst hs
  have hp : (∑ j ∈ J, x.p j * A j) = ∑ j ∈ J, y.p j * A j := by
    refine sum_congr rfl fun j hj => ?_
    rw [show x.p j = y.p j from congrFun (congrArg Prod.snd hs) ⟨j, hj⟩]
  unfold eval
  rw [hd, hp]
  exact add_le_add_left (add_le_add_left hu _) _

open scoped Classical

/-- At most one bounded integer per active port, including the terminal. The vertex
type itself need not be finite. -/
theorem card_slopes_le (hb : ∀ x ∈ S, (f x).Bounded J n) (hn : n ≤ N) (hc : J.card ≤ c) :
    (S.image (fun x => (f x).slopes J)).card ≤ (N + 1) ^ (c + 1) := by
  let decode : Fin (N + 1) × (↥J → Fin (N + 1)) → ℕ × (↥J → ℕ) :=
    fun v => (v.1, fun j => v.2 j)
  calc
    _ ≤ (univ.image decode).card := by
      apply card_le_card
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      obtain ⟨hd, hp⟩ := hb x hx
      exact mem_image.mpr ⟨⟨⟨_, Nat.lt_succ_of_le (hd.trans hn)⟩,
        fun j => ⟨_, Nat.lt_succ_of_le ((hp j j.property).trans hn)⟩⟩, mem_univ _, rfl⟩
    _ ≤ Fintype.card (Fin (N + 1) × (↥J → Fin (N + 1))) := card_image_le
    _ = (N + 1) ^ (J.card + 1) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, pow_succ']
    _ ≤ (N + 1) ^ (c + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hc)

/-- One original candidate of least intercept per realized slope vector. Ties may be
resolved arbitrarily; the retained labels still identify actual derivations. -/
structure IsPruning (J : Finset V) (f : α → Form V) (S R : Finset α) : Prop where
  subset : R ⊆ S
  unique : Set.InjOn (fun x => (f x).slopes J) ↑R
  keeps : ∀ x ∈ S, ∃ y ∈ R, (f y).slopes J = (f x).slopes J ∧ (f y).u ≤ (f x).u

theorem exists_pruning (J : Finset V) (f : α → Form V) (S : Finset α) :
    ∃ R : Finset α, IsPruning J f S R := by
  let key := fun x => (f x).slopes J
  let K := S.image key
  have select (k : K) : ∃ y ∈ S, key y = k.1 ∧ ∀ x ∈ S, key x = k.1 → (f y).u ≤ (f x).u := by
    obtain ⟨x, hx, he⟩ := mem_image.mp k.property
    have ne : (S.filter (fun y => key y = k.1)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
    obtain ⟨y, hy, hmin⟩ := exists_min_image _ (fun y => (f y).u) ne
    obtain ⟨hS, hk⟩ := mem_filter.mp hy
    exact ⟨y, hS, hk, fun z hz e => hmin z (mem_filter.mpr ⟨hz, e⟩)⟩
  choose pick hS hkey hmin using select
  refine ⟨K.attach.image pick, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    exact hS k
  · intro x hx y hy he
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    exact congrArg pick (Subtype.ext ((hkey k).symm.trans (he.trans (hkey l))))
  · intro x hx
    let k : K := ⟨key x, mem_image_of_mem key hx⟩
    exact ⟨pick k, mem_image_of_mem pick (mem_attach K k), hkey k, hmin k x hx rfl⟩

namespace IsPruning

theorem card_le (h : IsPruning J f S R) (hb : ∀ x ∈ S, (f x).Bounded J n)
    (hn : n ≤ N) (hc : J.card ≤ c) : R.card ≤ (N + 1) ^ (c + 1) := by
  rw [← card_image_iff.mpr h.unique]
  exact card_slopes_le (fun x hx => hb x (h.subset hx)) hn hc

theorem nonempty (h : IsPruning J f S R) (hs : S.Nonempty) : R.Nonempty := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy, _⟩ := h.keeps x hx
  exact ⟨y, hy⟩

/-- A single replacement works for all assignments, even with negative ports. -/
theorem dominates (h : IsPruning J f S R) {F : α → Cost V}
    (he : ∀ x ∈ S, ∀ B A, F x B A = (f x).eval J B A) (x : α) (hx : x ∈ S) :
    ∃ y ∈ R, ∀ B A, F y B A ≤ F x B A := by
  obtain ⟨y, hy, hk, hu⟩ := h.keeps x hx
  refine ⟨y, hy, fun B A => ?_⟩
  rw [he y (h.subset hy), he x hx]
  exact Form.eval_le_of_slopes hk hu B A

theorem min_eq (h : IsPruning J f S R) {F : α → Cost V}
    (he : ∀ x ∈ S, ∀ B A, F x B A = (f x).eval J B A) (hs : S.Nonempty) (B : ℚ) (A : V → ℚ) :
    R.inf' (h.nonempty hs) (fun x => F x B A) = S.inf' hs (fun x => F x B A) := by
  refine le_antisymm (le_inf' hs _ ?_) (inf'_mono _ h.subset (h.nonempty hs))
  intro x hx
  obtain ⟨y, hy, hle⟩ := h.dominates he x hx
  exact inf'_le_of_le _ hy (hle B A)

end IsPruning

/-- The signed table can be pruned once before the argument tuple is known. The same
representatives attain the minimum for every input; an empty table remains empty. -/
theorem Derives.prune [DecidableEq V] {F : α → Cost V}
    (h : ∀ x ∈ S, Derives J n (F x)) (hn : n ≤ N) (hc : J.card ≤ c) :
    ∃ (f : α → Form V) (R : Finset α),
      (∀ x ∈ S, (f x).Bounded J n ∧ ∀ B A, F x B A = (f x).eval J B A) ∧
      ∃ hr : IsPruning J f S R, R.card ≤ (N + 1) ^ (c + 1) ∧
        ∀ (hs : S.Nonempty) (B : ℚ) (A : V → ℚ),
          R.inf' (hr.nonempty hs) (fun x => F x B A) = S.inf' hs (fun x => F x B A) := by
  have : Nonempty (Form V) := ⟨⟨0, 0, fun _ => 0⟩⟩
  choose! f hb he using fun x hx => (h x hx).affine
  obtain ⟨R, hr⟩ := exists_pruning J f S
  exact ⟨f, R, fun x hx => ⟨hb x hx, he x hx⟩, hr, hr.card_le hb hn hc, hr.min_eq he⟩

end JoinOrder.TreeClsMT.Affine

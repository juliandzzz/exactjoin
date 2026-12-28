import JoinOrderNext.TTNBasic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform bonds on a complete two-hub graph

The size, crossing price and work functions count all shared bonds, also in a cycle.
Legality here requires a nonempty cut, not the single-edge cuts of the tree model.
The instance starts at equal-cardinality Product Partition with square total product.
-/

namespace JoinOrder.TTN.Cyclic

open Finset JoinTree

variable {V : Type} [DecidableEq V]

/-- Binary contractions without outer products. All crossing edges close together. -/
def Legal (G : Network V) : JoinTree V → Prop
  | .leaf _ => True
  | .join l r => Legal G l ∧ Legal G r ∧ Disjoint l.leafSet r.leafSet ∧
      (G.cross l.leafSet r.leafSet).Nonempty

def Passes [Fintype V] (G : Network V) (U : ℚ) : Prop :=
  ∃ t, Legal G t ∧ t.leafSet = univ ∧ (G.work t : ℚ) < U

structure Instance (I : Type) [Fintype I] where
  m : ℕ
  s : ℕ
  x : I → ℕ
  hm : 2 ≤ m
  count : Fintype.card I = 2 * m
  positive : ∀ i, 0 < x i
  square : ∏ i, x i = s ^ 2

abbrev Vertex (I : Type) := Bool ⊕ I

def edge {I : Type} (e : Bool × I) : Vertex I × Vertex I := (.inl e.1, .inr e.2)

private theorem edge_injective {I : Type} : Function.Injective (edge (I := I)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simpa [edge] using h

namespace Instance

variable {I : Type} [Fintype I] (D : Instance I)

def Partition : Prop := ∃ S : Finset I, S.card = D.m ∧ ∏ i ∈ S, D.x i = D.s

def P := ∏ i, D.x i
def Q := 16 * D.m * D.P
def b (i : I) := D.Q * D.x i
def d := 2 * univ.sup D.b
def A := 2 * D.d
def K := D.A * D.d ^ (2 * D.m) * D.d
def B := D.K * D.Q ^ D.m
def Z := D.A ^ 2 * D.d ^ (2 * D.m) * ∏ i, D.b i
def U : ℚ := D.Z + (D.B : ℚ) * (2 * D.s + 1 / 2)

/-- A common upper bound for any proper prefix of a side of length `m`. -/
def E := D.K * D.Q ^ (D.m - 1) * D.P

theorem P_pos : 0 < D.P := prod_pos fun i _ => D.positive i

theorem s_pos : 0 < D.s := by
  have h : 0 < ∏ i, D.x i := D.P_pos
  rw [D.square] at h
  exact Nat.pos_of_ne_zero fun he => by simp [he] at h

theorem Q_large : 4 * D.s + 1 < 2 * D.Q := by
  have hs : D.s ≤ D.P := by
    unfold P
    rw [D.square, sq]
    exact Nat.le_mul_of_pos_right _ D.s_pos
  have h := Nat.mul_le_mul_right D.P (show 32 ≤ 16 * D.m by have := D.hm; omega)
  unfold Q
  have := D.P_pos
  omega

theorem Q_pos : 0 < D.Q := by have := D.Q_large; omega

theorem b_pos (i : I) : 0 < D.b i := Nat.mul_pos D.Q_pos (D.positive i)

theorem twice_b_le (i : I) : 2 * D.b i ≤ D.d :=
  Nat.mul_le_mul_left 2 (Finset.le_sup (f := D.b) (mem_univ i))

theorem d_gt_one : 1 < D.d := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by
    rw [D.count]; have := D.hm; omega)
  have := D.twice_b_le i
  have := D.b_pos i
  omega

theorem d_pos : 0 < D.d := Nat.zero_lt_of_lt D.d_gt_one
theorem A_pos : 0 < D.A := Nat.mul_pos (by decide) D.d_pos
theorem K_pos : 0 < D.K := Nat.mul_pos (Nat.mul_pos D.A_pos (pow_pos D.d_pos _)) D.d_pos
theorem B_pos : 0 < D.B := Nat.mul_pos D.K_pos (pow_pos D.Q_pos _)

theorem prod_b (S : Finset I) :
    ∏ i ∈ S, D.b i = D.Q ^ S.card * ∏ i ∈ S, D.x i := by
  simp only [b, prod_mul_distrib, prod_const]

theorem Z_eq : D.Z = D.B * (2 * D.Q ^ D.m * D.P) := by
  unfold Z B K
  rw [D.prod_b, card_univ, D.count, two_mul D.m, pow_add]
  unfold P A
  ring

theorem Z_large : D.B * (4 * D.s + 1) < 2 * D.Z := by
  have hQ : D.Q ≤ D.Q ^ D.m := by
    simpa using Nat.pow_le_pow_right D.Q_pos (show 1 ≤ D.m by have := D.hm; omega)
  have hQP : D.Q ^ D.m ≤ D.Q ^ D.m * D.P := Nat.le_mul_of_pos_right _ D.P_pos
  have h : 4 * D.s + 1 < 2 * (2 * D.Q ^ D.m * D.P) := by
    rw [mul_assoc 2]; have := D.Q_large; omega
  rw [D.Z_eq, mul_left_comm 2 D.B]
  exact Nat.mul_lt_mul_of_pos_left h D.B_pos

theorem prefix_budget : 16 * D.m * D.E = D.B := by
  have hm : D.m - 1 + 1 = D.m := by have := D.hm; omega
  calc
    _ = D.K * (D.Q ^ (D.m - 1) * D.Q) := by unfold E Q; ring
    _ = _ := by rw [← pow_succ, hm]; rfl

theorem prefix_bound {S : Finset I} (h : S.card < D.m) :
    D.K * (∏ i ∈ S, D.b i) ≤ D.E := by
  have hx : (∏ i ∈ S, D.x i) ≤ D.P :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ S) (fun _ _ => Nat.zero_le _)
      (fun i _ _ => D.positive i)
  rw [D.prod_b, E, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right D.Q_pos (by omega))) hx

theorem passes_iff (n : ℕ) :
    (n : ℚ) < D.U ↔ 2 * n < 2 * D.Z + D.B * (4 * D.s + 1) := by
  unfold U
  have h : (n : ℚ) < D.Z + (D.B : ℚ) * (2 * D.s + 1 / 2) ↔
      2 * (n : ℚ) < 2 * D.Z + (D.B : ℚ) * (4 * D.s + 1) := by constructor <;> intro <;> linarith
  rw [h]
  norm_cast

theorem U_pos : 0 < D.U := by
  have h : 0 < D.B * (4 * D.s + 1) := Nat.mul_pos D.B_pos (by omega)
  simpa using (D.passes_iff 0).mpr (by omega)

variable [DecidableEq I]

/-- One oriented record per edge of `K_{2,2m}`. -/
def net : Network (Vertex I) where
  edges := univ.image edge
  dim := fun _ => D.d
  leg := Sum.elim (fun _ => D.A) D.b
  dim_pos := fun _ => D.d_pos
  leg_pos := by rintro (a | i); exact D.A_pos; exact D.b_pos i

theorem mem_edges {e : Vertex I × Vertex I} :
    e ∈ D.net.edges ↔ ∃ a : Bool, ∃ i : I, e = (.inl a, .inr i) := by
  simp [net, edge, eq_comm]

theorem uniform (e : Vertex I × Vertex I) : D.net.dim e = D.d ∧ 1 < D.d :=
  ⟨rfl, D.d_gt_one⟩

/-- The support of one hub together with the items already attached to it. -/
def star {I : Type} [DecidableEq I] (a : Bool) (S : Finset I) : Finset (Vertex I) :=
  insert (.inl a) (S.image Sum.inr)

omit [Fintype I] in
@[simp] theorem hub_mem {a b : Bool} {S : Finset I} : Sum.inl b ∈ star a S ↔ b = a := by
  simp [star]

omit [Fintype I] in
@[simp] theorem item_mem {a : Bool} {S : Finset I} {i : I} : Sum.inr i ∈ star a S ↔ i ∈ S := by
  simp [star]

omit [Fintype I] in
theorem star_disjoint {S T : Finset I} :
    Disjoint (star false S) (star true T) ↔ Disjoint S T := by
  simp only [disjoint_left]
  constructor
  · intro h i hi hi'
    exact h (item_mem.mpr hi) (item_mem.mpr hi')
  · rintro h (a | i)
    · simp
    · simpa using @h i

theorem star_cover (S : Finset I) : star false S ∪ star true Sᶜ = univ := by
  ext (a | i)
  · cases a <;> simp
  · simp [or_not]

theorem cross_item (a : Bool) (S : Finset I) (i : I) :
    D.net.cross (star a S) {.inr i} = {edge (a, i)} := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [Network.cross, net, edge, star, Prod.ext_iff]

/-- Each item contributes exactly one boundary edge at a one-hub support. -/
theorem size_star (a : Bool) (S : Finset I) :
    D.net.size (star a S) = D.A * (∏ i ∈ S, D.b i) * D.d ^ (2 * D.m) := by
  have legs : ∏ v ∈ star a S, D.net.leg v = D.A * ∏ i ∈ S, D.b i := by
    unfold star
    rw [prod_insert (by simp), prod_image Sum.inr_injective.injOn]
    rfl
  rw [Network.size, legs]
  congr 1
  rw [Network.boundary, prod_filter]
  change (∏ e ∈ univ.image edge, _) = _
  rw [prod_image edge_injective.injOn, Fintype.prod_prod_type_right]
  have hc : (∏ _i : I, D.d) = D.d ^ (2 * D.m) := by rw [prod_const, card_univ, D.count]
  rw [← hc]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  cases a <;> by_cases hi : i ∈ S <;> simp [edge, hi, net]

theorem price_meeting {S T : Finset I} (hd : Disjoint S T) :
    D.net.price (star false S) (star true T) = D.d ^ (S ∪ T).card := by
  rw [Network.price, Network.cross, prod_filter]
  change (∏ e ∈ univ.image edge, _) = _
  rw [prod_image edge_injective.injOn, Fintype.prod_prod_type_right]
  have hc : (∏ i : I, if i ∈ S ∪ T then D.d else 1) = D.d ^ (S ∪ T).card := by
    rw [prod_ite_mem_eq, prod_const]
  rw [← hc]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  by_cases hi : i ∈ S
  · have hi' := disjoint_left.mp hd hi
    simp [edge, hi, hi', net]
  · by_cases hi' : i ∈ T <;> simp [edge, hi, hi', net]

/-- A junction omitting some items replaces each missing open leg by an extra bond. -/
theorem meeting_charge {S T : Finset I} (hd : Disjoint S T) :
    D.net.price (star false S) (star true T) * D.net.size (star false S ∪ star true T) =
      D.A ^ 2 * D.d ^ (2 * D.m) * (∏ i ∈ S ∪ T, D.b i) * ∏ _i ∈ (S ∪ T)ᶜ, D.d := by
  apply Nat.eq_of_mul_eq_mul_left (D.net.price_pos (star false S) (star true T))
  rw [← mul_assoc, ← sq, ← Network.size_mul _ (star_disjoint.mpr hd),
    D.size_star, D.size_star, D.price_meeting hd, prod_const, prod_union hd]
  have h : D.d ^ (S ∪ T).card * D.d ^ (S ∪ T)ᶜ.card = D.d ^ (2 * D.m) := by
    rw [← pow_add, card_add_card_compl, D.count]
  calc
    _ = D.A ^ 2 * D.d ^ (2 * D.m) * ((∏ i ∈ S, D.b i) * ∏ i ∈ T, D.b i) *
        D.d ^ (2 * D.m) := by ring
    _ = _ := by
      conv_lhs => rhs; rw [← h]
      ring

end Instance

end JoinOrder.TTN.Cyclic

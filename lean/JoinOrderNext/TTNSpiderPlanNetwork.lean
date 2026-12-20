import JoinOrderNext.TTNSpiderPlanRoute
import JoinOrderNext.TTNSpiderInteger

/-!
# The integer spider as an actual tensor network

Each edge is oriented away from the hub. Computing the four possible operand boundaries
gives the attachment operator and the separate bill of a preassembled arm.
-/

namespace JoinOrder.TTN.Spider

open Vertex Move Finset

variable {I : Type} [DecidableEq I] [Fintype I]

def stem (i : I) : Vertex I × Vertex I := (hub, mid i)
def twig (i : I) : Vertex I × Vertex I := (mid i, tip i)

def cut : Move I → Vertex I × Vertex I
  | .start i | .pack i => stem i
  | .finish i => twig i

namespace Instance

variable (J : Instance I)

def network : Network (Vertex I) where
  edges := univ.image stem ∪ univ.image twig
  leg
    | .hub => J.H
    | .mid i => J.c i
    | .tip i => J.b i
  dim e := match e.2 with
    | .hub => 1
    | .mid i => J.D i
    | .tip i => J.d i
  leg_pos v := by
    cases v with
    | hub => exact J.H_pos
    | mid i => exact J.c_pos i
    | tip i => exact J.b_pos i
  dim_pos e := by
    cases e.2 with
    | hub => exact Nat.one_pos
    | mid i => exact J.D_pos i
    | tip i => exact J.d_pos i

def ratings (i : I) : ℚ := J.c i

omit [DecidableEq I] in
theorem ratings_gt (i : I) : 2 < J.ratings i := by
  unfold ratings
  exact_mod_cast J.c_gt_two i

def bill : Move I → ℕ
  | .pack i => J.B i
  | _ => 0

theorem edges_iff {e : Vertex I × Vertex I} : e ∈ J.network.edges ↔
    (∃ i, stem i = e) ∨ ∃ i, twig i = e := by simp [network]

theorem hub_size : J.network.size {hub} * J.L = J.Z := by
  have h : J.network.boundary {hub} = univ.image stem := by
    ext ⟨v, w⟩
    cases v <;> cases w <;> simp [Network.boundary, edges_iff, stem, twig]
  have hi : Function.Injective (@stem I) := fun _ _ he => mid.inj (congrArg Prod.snd he)
  rw [Network.size, h, prod_image hi.injOn, prod_singleton]
  change (J.H * ∏ i, J.D i) * J.L = _
  rw [Z, mul_right_comm]

theorem mid_size (i : I) : J.network.size {mid i} = J.c i * (J.D i * J.d i) := by
  have h : J.network.boundary {mid i} = {stem i, twig i} := by
    ext ⟨v, w⟩
    cases v <;> cases w <;> simp [Network.boundary, edges_iff, stem, twig]; grind
  have hn : stem i ∉ ({twig i} : Finset _) := by simp [stem, twig]
  rw [Network.size, h, prod_insert hn, prod_singleton, prod_singleton]
  rfl

theorem tip_size (i : I) : J.network.size {tip i} = J.b i * J.d i := by
  have h : J.network.boundary {tip i} = {twig i} := by
    ext ⟨v, w⟩
    cases v <;> cases w <;> simp [Network.boundary, edges_iff, stem, twig]; grind
  rw [Network.size, h, prod_singleton, prod_singleton]
  rfl

theorem pair_size (i : I) : J.network.size {mid i, tip i} = J.c i * J.b i * J.D i := by
  have h : J.network.boundary {mid i, tip i} = {stem i} := by
    ext ⟨v, w⟩
    cases v <;> cases w <;> simp [Network.boundary, edges_iff, stem, twig]; grind
  rw [Network.size, h, prod_insert (by simp), prod_singleton, prod_singleton]
  rfl

theorem cherry_cross (i : I) : J.network.cross {mid i} {tip i} = {twig i} := by
  ext ⟨v,w⟩
  cases v <;> cases w <;> simp [Network.cross, edges_iff, stem, twig]; grind

theorem cherry_cost (i : I) :
    J.network.price {mid i} {tip i} * J.network.size ({mid i} ∪ {tip i}) = J.B i := by
  rw [J.network.price_eq (J.cherry_cross i), singleton_union, J.pair_size]
  change J.d i * _ = _
  unfold B
  ring

theorem route_cross {xs X a} (h : Route xs X) (hd : Disjoint X (operand a))
    (hr : Ready X a) : J.network.cross X (operand a) = {cut a} := by
  have hh := h.hub_mem
  ext ⟨v, w⟩
  cases a with
  | start i =>
    have hn : tip i ∉ X := fun ht => disjoint_left.mp hd (h.tip_mid i ht) (by simp [operand])
    cases v <;> cases w <;> simp [Network.cross, edges_iff, stem, twig, operand, cut, hh]; grind
  | finish i =>
    change mid i ∈ X at hr
    cases v <;> cases w <;> simp [Network.cross, edges_iff, stem, twig, operand, cut]; grind
  | pack i =>
    simp [operand] at hd
    cases v <;> cases w <;> simp [Network.cross, edges_iff, stem, twig, operand, cut, hh]; grind

theorem ready_of_cross {X a} (hc : (J.network.cross X (operand a)).card = 1) : Ready X a := by
  cases a with
  | start | pack => trivial
  | finish i =>
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (J.network.cross X (operand (.finish i))).card)
    simp only [Network.cross, mem_filter, edges_iff] at he
    rcases he with ⟨(⟨j, rfl⟩ | ⟨j, rfl⟩), h⟩ <;> simp [operand, stem, twig, Ready] at h ⊢; grind

/-- Direct substitution into the current-size multiplier and charge. The unnormalized
charge in `Op.attach` carries one factor of `L`. -/
theorem move_op (a : Move I) :
    Op.attach (J.network.dim (cut a)) ((J.network.size (operand a) : ℚ) / J.network.dim (cut a)) =
      ⟨scale J.u J.ratings a, J.L * charge J.u J.ratings a⟩ := by
  cases a with
  | start i =>
    have hc : (J.c i : ℚ) ≠ 0 := by exact_mod_cast (J.c_pos i).ne'
    have hu := J.u_pos i
    have hL : 0 < (J.L : ℚ) := by exact_mod_cast J.L_pos
    change Op.attach (J.D i) ((J.network.size {mid i} : ℚ) / J.D i) = _
    rw [J.mid_size]
    simp only [Op.attach, Op.mk.injEq, scale, charge, rank, Nat.cast_mul, J.d_eq, J.D_eq]
    constructor <;> field_simp
  | pack i =>
    have hc : (J.c i : ℚ) ≠ 0 := by exact_mod_cast (J.c_pos i).ne'
    have hu := J.u_pos i
    have hL : 0 < (J.L : ℚ) := by exact_mod_cast J.L_pos
    have ht := sub_pos.mpr (J.u_lt_one i)
    change Op.attach (J.D i) ((J.network.size {mid i, tip i} : ℚ) / J.D i) = _
    rw [J.pair_size, scale_pack _ _ _ (J.u_lt_one i)]
    simp only [Op.attach, Op.mk.injEq, charge, Nat.cast_mul, J.b_eq, J.D_eq]
    constructor <;> field_simp
  | finish i =>
    have hc : (J.c i : ℚ) ≠ 0 := by exact_mod_cast (J.c_pos i).ne'
    have hu := J.u_pos i
    have hL : 0 < (J.L : ℚ) := by exact_mod_cast J.L_pos
    have ht := sub_pos.mpr (J.u_lt_one i)
    change Op.attach (J.d i) ((J.network.size {tip i} : ℚ) / J.d i) = _
    rw [J.tip_size, scale_finish _ _ _ (J.u_lt_one i) (J.ratings_gt i)]
    simp only [Op.attach, Op.mk.injEq, charge, ratings, Nat.cast_mul, J.b_eq, J.d_eq]
    constructor <;> field_simp

omit [Fintype I] in
/-- Any oriented or reversed cherry below a hub path contributes exactly the same bill. -/
private theorem sides {a b : Move I} {i : I} (hd : Disjoint (operand a) (operand b))
    (hm : mid i ∈ operand a) (ht : tip i ∈ operand b) : a = start i ∧ b = finish i := by
  have hna := disjoint_right.mp hd ht
  have hnb := disjoint_left.mp hd hm
  constructor
  · cases a <;> simp [operand] at hm hna ⊢ <;> grind
  · cases b <;> simp [operand] at ht hnb ⊢ <;> grind

/-- There are no larger connected off-hub siblings, even in an unrestricted binary plan. -/
theorem branch {t : JoinTree (Vertex I)} (hv : J.network.Valid t) (hn : hub ∉ t.leafSet) :
    ∃ a : Move I, t.leafSet = operand a ∧ J.network.work t = J.bill a := by
  induction t with
  | leaf v =>
    cases v with
    | hub => simp at hn
    | mid i => exact ⟨.start i, by simp [operand], rfl⟩
    | tip i => exact ⟨.finish i, by simp [operand], rfl⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, hc⟩ := hv
    simp only [JoinTree.leafSet_join, mem_union, not_or] at hn
    obtain ⟨a, ha, wa⟩ := ihl hl hn.1
    obtain ⟨b, hb, wb⟩ := ihr hr hn.2
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (J.network.cross l.leafSet r.leafSet).card)
    simp only [Network.cross, mem_filter, edges_iff] at he
    rcases he with ⟨(⟨i, rfl⟩ | ⟨i, rfl⟩), h⟩
    · simp [stem, hn.1, hn.2] at h
    rw [ha, hb] at hd h
    refine ⟨.pack i, ?_⟩
    simp only [JoinTree.leafSet_join, Network.work, ha, hb, wa, wb]
    rcases h with ⟨hm, ht⟩ | ⟨ht, hm⟩
    · obtain ⟨rfl, rfl⟩ := sides hd hm ht
      exact ⟨by simp [operand], by simpa only [operand, bill, zero_add] using J.cherry_cost i⟩
    · obtain ⟨rfl, rfl⟩ := sides hd.symm hm ht
      rw [J.network.price_comm, union_comm]
      exact ⟨by simp [operand], by simpa only [operand, bill, zero_add] using J.cherry_cost i⟩

theorem branch_exists (a : Move I) :
    ∃ t, J.network.On t (operand a) ∧ J.network.work t = J.bill a := by
  cases a with
  | start i => exact ⟨.leaf (mid i), ⟨trivial, by simp [operand]⟩, rfl⟩
  | finish i => exact ⟨.leaf (tip i), ⟨trivial, by simp [operand]⟩, rfl⟩
  | pack i =>
    refine ⟨.join (.leaf (mid i)) (.leaf (tip i)), ⟨?_, by simp [operand]⟩, ?_⟩
    · simp [Network.Valid, J.cherry_cross]
    · simpa only [Network.work, JoinTree.leafSet_leaf, zero_add, bill] using J.cherry_cost i

end Instance

end JoinOrder.TTN.Spider

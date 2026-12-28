module

public import JoinOrderNext.TreeClsMTFPTASModel
public import JoinOrderNext.TreeClsMTFPTASRound
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Product potential and exact replay for rounded multiplicative derivations

The product of exact-to-rounded ratios, not their maximum, survives coalescence of
several parent ports. Siblings may reuse a variable because their costs are added.
-/

namespace JoinOrder.TreeClsMT.FPTAS

open Finset

variable {V : Type*}

/-- Product potential on the current ports; unused labels never enter the product. -/
def ratio (S : Finset V) (x y : V → ℚ) : ℚ := ∏ j ∈ S, x j / y j

/-- Comparison of exact `x` and approximate `y`, including the product budget `b`. -/
structure Approx (S : Finset V) (x y : V → ℚ) (b : ℚ) : Prop where
  pos : ∀ j ∈ S, 0 < y j
  le : ∀ j ∈ S, y j ≤ x j
  bound : ratio S x y ≤ b

/-- An additive comparison; unlike a ratio, this also covers zero total costs. -/
def CostBounds (b rounded exact : ℚ) : Prop :=
  0 ≤ rounded ∧ rounded ≤ exact ∧ exact ≤ b * rounded

variable {S T : Finset V} {x y : V → ℚ} {b b' : ℚ} {K c N ℓ : ℕ}

theorem CostBounds.add {u v s t : ℚ} (h : CostBounds b u v) (g : CostBounds b s t) :
    CostBounds b (u + s) (v + t) :=
  ⟨add_nonneg h.1 g.1, add_le_add h.2.1 g.2.1,
    (add_le_add h.2.2 g.2.2).trans_eq (mul_add _ _ _).symm⟩

theorem CostBounds.mono {u v : ℚ} (h : CostBounds b u v) (hb : b ≤ b') :
    CostBounds b' u v :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right hb h.1)⟩

theorem Monomial.ratio_eval (m : Monomial V) (h : 0 < m.coeff) (x y : V → ℚ) :
    m.eval x / m.eval y = ratio m.supp x y := by
  rw [Monomial.eval, Monomial.eval, mul_div_mul_left _ _ h.ne', ratio, prod_div_distrib]

namespace Approx

theorem refl (hx : ∀ j ∈ S, 0 < x j) : Approx S x x 1 := by
  refine ⟨hx, fun _ _ => le_rfl, ?_⟩
  exact le_of_eq (prod_eq_one fun j hj => div_self (hx j hj).ne')

theorem ratio_subset (a : Approx S x y b) (h : T ⊆ S) : ratio T x y ≤ ratio S x y := by
  have hratio (j) (hj : j ∈ S) : 1 ≤ x j / y j := (one_le_div (a.pos j hj)).mpr (a.le j hj)
  exact prod_le_prod_of_subset_of_one_le₀ h
    (fun j hj => zero_le_one.trans (hratio j (h hj))) (fun j hj _ => hratio j hj)

theorem eval_pos_le (a : Approx S x y b) {m : Monomial V} (hm : m.Valid S) :
    0 < m.eval y ∧ m.eval y ≤ m.eval x := by
  have hp (j) (hj : j ∈ m.supp) := a.pos j (hm.2 hj)
  exact ⟨mul_pos hm.1 (prod_pos hp), mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j hj => (hp j hj).le) (fun j hj => a.le j (hm.2 hj))) hm.1.le⟩

/-- Each child ratio product equals the ratio product on the union of its disjoint
supports. Omitting parent ports cannot increase the potential. -/
theorem ratio_transfer (a : Approx S x y b) {f : V → Monomial V} (hf : MapOK S T f) :
    ratio T (evalMap f x) (evalMap f y) ≤ ratio S x y := by
  classical
  let U := T.biUnion fun j => (f j).supp
  have hU : U ⊆ S := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    exact (hf.1 j hj).2 hij
  apply le_trans _ (a.ratio_subset hU)
  unfold ratio U
  rw [prod_biUnion hf.2]
  exact le_of_eq (prod_congr rfl fun j hj => (f j).ratio_eval (hf.1 j hj).1 x y)

theorem transfer (a : Approx S x y b) {f : V → Monomial V} (hf : MapOK S T f) :
    Approx T (evalMap f x) (evalMap f y) b :=
  ⟨fun j hj => (a.eval_pos_le (hf.1 j hj)).1, fun j hj => (a.eval_pos_le (hf.1 j hj)).2,
    (a.ratio_transfer hf).trans a.bound⟩

theorem toll (a : Approx S x y b) {L : List (Monomial V)} (hL : ∀ m ∈ L, m.Valid S) :
    CostBounds b (tollCost L y) (tollCost L x) := by
  induction L with
  | nil => simp [tollCost, CostBounds]
  | cons m L ih =>
    obtain ⟨hm, ht⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hp, hle⟩ := a.eval_pos_le hm
    have h : CostBounds b (m.eval y) (m.eval x) := by
      refine ⟨hp.le, hle, (div_le_iff₀ hp).mp ?_⟩
      rw [m.ratio_eval hm.1]
      exact (a.ratio_subset hm.2).trans a.bound
    simpa [tollCost] using h.add (ih ht)

/-- One round of the whole vector introduces at most one factor per port. -/
theorem ratio_round (a : Approx S x y b) (hK : 0 < K) :
    ratio S x (R K ∘ y) ≤ ratio S x y * α K ^ S.card := by
  have hr (j) (hj : j ∈ S) := R_bounds hK (a.pos j hj)
  have hprod : ratio S y (R K ∘ y) ≤ α K ^ S.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun j hj => div_nonneg (a.pos j hj).le (hr j hj).1.le)
      fun j hj => (div_le_iff₀ (hr j hj).1).mpr (hr j hj).2.2
  have hxy : 0 ≤ ratio S x y := prod_nonneg fun j hj =>
    div_nonneg ((a.pos j hj).le.trans (a.le j hj)) (a.pos j hj).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hprod hxy)
  unfold ratio
  rw [← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun j hj => (div_mul_div_cancel₀ (a.pos j hj).ne').symm)

theorem enter (a : Approx S x y (α K ^ ((c + 1) * ℓ))) (hK : 0 < K) (hS : S.card ≤ c + 1) :
    Approx S x (R K ∘ y) (α K ^ ((c + 1) * (ℓ + 1))) := by
  have hr (j) (hj : j ∈ S) := R_bounds hK (a.pos j hj)
  refine ⟨fun j hj => (hr j hj).1, fun j hj => (hr j hj).2.1.trans (a.le j hj), ?_⟩
  calc
    _ ≤ ratio S x y * α K ^ S.card := a.ratio_round hK
    _ ≤ α K ^ ((c + 1) * ℓ) * α K ^ S.card :=
      mul_le_mul_of_nonneg_right a.bound (zero_le_one.trans (one_le_pow₀ (one_le_α K)))
    _ ≤ _ := by
      rw [← pow_add, Nat.mul_succ]
      exact pow_le_pow_right₀ (one_le_α K) (Nat.add_le_add_left hS _)

end Approx


namespace Deriv

variable {D A : Deriv V} {u v : V → ℚ}

theorem Valid.card (h : D.Valid c) : D.ports.card ≤ c + 1 := by
  cases D <;> exact h.1

/-- A call encountered in simultaneous exact and rounded evaluation of a fixed `D`.
Depth counts calls from one. The last two arguments are the inputs *before* entry
rounding; the child uses its parent’s already rounded vector. -/
inductive Visit (K : ℕ) (D : Deriv V) (x : V → ℚ) :
    ℕ → Deriv V → (V → ℚ) → (V → ℚ) → Prop where
  | root : Visit K D x 1 D x x
  | left {ℓ S L f g l r u v} : Visit K D x ℓ (fork S L f g l r) u v →
      Visit K D x (ℓ + 1) l (evalMap f u) (evalMap f (R K ∘ v))
  | right {ℓ S L f g l r u v} : Visit K D x ℓ (fork S L f g l r) u v →
      Visit K D x (ℓ + 1) r (evalMap g u) (evalMap g (R K ∘ v))

/-- Joint path invariant: every visited call stays valid, has enough remaining depth,
and after rounding has the claimed componentwise order and product potential. -/
theorem Visit.invariant (w : Visit K D x ℓ A u v) (hD : D.Valid c)
    (hx : ∀ j ∈ D.ports, 0 < x j) (hK : 0 < K) :
    A.Valid c ∧ ℓ + A.depth ≤ 1 + D.depth ∧
      Approx A.ports u (R K ∘ v) (α K ^ ((c + 1) * ℓ)) := by
  induction w with
  | root =>
    refine ⟨hD, le_rfl, ?_⟩
    have a : Approx D.ports x x (α K ^ ((c + 1) * 0)) := by simpa using Approx.refl hx
    exact a.enter hK hD.card
  | left _ ih =>
    obtain ⟨h, hd, a⟩ := ih
    obtain ⟨_, _, hf, _, hl, _⟩ := h
    refine ⟨hl, ?_, (a.transfer hf).enter hK hl.card⟩
    rw [depth] at hd
    omega
  | right _ ih =>
    obtain ⟨h, hd, a⟩ := ih
    obtain ⟨_, _, _, hg, _, hr⟩ := h
    refine ⟨hr, ?_, (a.transfer hg).enter hK hr.card⟩
    rw [depth] at hd
    omega

/-- At each call the rounded vector is downwards and its product loss is bounded in
terms of the actual call depth, not the size of the whole subtree. -/
theorem Visit.bounds (w : Visit K D x ℓ A u v) (hD : D.Valid c)
    (hx : ∀ j ∈ D.ports, 0 < x j) (hK : 0 < K) :
    A.Valid c ∧ ℓ ≤ D.depth ∧ Approx A.ports u (R K ∘ v) (α K ^ ((c + 1) * ℓ)) := by
  obtain ⟨h, hd, a⟩ := w.invariant hD hx hK
  have := A.depth_pos
  exact ⟨h, by omega, a⟩

/-- Bound every local term by the root depth budget before adding the two branches. -/
theorem Visit.cost_bounds (w : Visit K D x ℓ A u v) (hD : D.Valid c)
    (hx : ∀ j ∈ D.ports, 0 < x j) (hK : 0 < K) :
    CostBounds (α K ^ ((c + 1) * D.depth)) (A.cost (R K) v) (A.cost id u) := by
  induction A generalizing ℓ u v with
  | leaf S L =>
    obtain ⟨h, hd, a⟩ := w.bounds hD hx hK
    exact (a.toll h.2).mono (pow_le_pow_right₀ (one_le_α K) (Nat.mul_le_mul_left _ hd))
  | fork S L f g l r ihl ihr =>
    obtain ⟨h, hd, a⟩ := w.bounds hD hx hK
    have ht := (a.toll h.2.1).mono (pow_le_pow_right₀ (one_le_α K) (Nat.mul_le_mul_left _ hd))
    exact (ht.add (ihl w.left)).add (ihr w.right)

theorem depth_bounds (hD : D.Valid c) (hx : ∀ j ∈ D.ports, 0 < x j) (hK : 0 < K) :
    CostBounds (α K ^ ((c + 1) * D.depth)) (D.cost (R K) x) (D.cost id x) :=
  Visit.root.cost_bounds hD hx hK

theorem power_bounds (hD : D.Valid c) (hd : D.depth ≤ 2 * N)
    (hx : ∀ j ∈ D.ports, 0 < x j) (hK : 0 < K) :
    CostBounds (α K ^ (2 * (c + 1) * N)) (D.cost (R K) x) (D.cost id x) := by
  apply (depth_bounds hD hx hK).mono
  apply pow_le_pow_right₀ (one_le_α K)
  exact (Nat.mul_le_mul_left (c + 1) hd).trans_eq (by ring)

/-- Cost guarantee for any fixed complete derivation, including the zero-cost base. -/
theorem relative_error {ε : ℚ} (hD : D.Valid c) (hd : D.depth ≤ 2 * N)
    (hx : ∀ j ∈ D.ports, 0 < x j) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    D.cost (R (K₀ c N ε)) x ≤ D.cost id x ∧
      D.cost id x ≤ (1 + ε) * D.cost (R (K₀ c N ε)) x := by
  have hN : 0 < N := by
    have := D.depth_pos
    omega
  exact ((power_bounds hD hd hx (K₀_pos hN hε)).mono (α_pow_le hN hε hε1)).2

end Deriv

variable {ε : ℚ}

/-- The admissibility predicate concerns only the derivation, not rounded values.
Hence the very same minimizer can be replayed and compared with *every* exact candidate. -/
theorem replay {admissible : Deriv V → Prop} {best : Deriv V}
    (hall : ∀ D, admissible D → D.Valid c ∧ D.depth ≤ 2 * N ∧ ∀ j ∈ D.ports, 0 < x j)
    (hbest : admissible best)
    (hmin : ∀ D, admissible D → best.cost (R (K₀ c N ε)) x ≤ D.cost (R (K₀ c N ε)) x)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ D, admissible D → best.cost id x ≤ (1 + ε) * D.cost id x := by
  intro D hD
  obtain ⟨hb, db, xb⟩ := hall best hbest
  obtain ⟨hd, dd, xd⟩ := hall D hD
  exact (Deriv.relative_error hb db xb hε hε1).2.trans (mul_le_mul_of_nonneg_left
    ((hmin D hD).trans (Deriv.relative_error hd dd xd hε hε1).1) (by positivity))

/-- For a nonempty finite candidate family the rounded minimizer exists, and the same
witness gives the relative guarantee when evaluated exactly. -/
theorem exists_replay (C : Finset (Deriv V)) (hne : C.Nonempty)
    (hall : ∀ D ∈ C, D.Valid c ∧ D.depth ≤ 2 * N ∧ ∀ j ∈ D.ports, 0 < x j)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ best ∈ C, (∀ D ∈ C, best.cost (R (K₀ c N ε)) x ≤ D.cost (R (K₀ c N ε)) x) ∧
      ∀ D ∈ C, best.cost id x ≤ (1 + ε) * D.cost id x := by
  obtain ⟨best, hb, hmin⟩ := C.exists_min_image (fun D => D.cost (R (K₀ c N ε)) x) hne
  exact ⟨best, hb, hmin, replay (admissible := (· ∈ C)) hall hb hmin hε hε1⟩

end JoinOrder.TreeClsMT.FPTAS

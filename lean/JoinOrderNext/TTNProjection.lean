import JoinOrderNext.TTNBasic

/-!
# Uniform contraction as a product objective and projection across a separator

All masses are rational. Projection uses only the single crossing and the validity of
the input plan. In particular it works inside a subproblem with external bonds still open.
The local potential estimates also allow the price changes of the two-bond algorithm.
-/

namespace JoinOrder.TTN

open Finset JoinTree

variable {V : Type} [DecidableEq V]

def productMass (w : V → ℚ) (X : Finset V) : ℚ := ∏ v ∈ X, w v

/-- One charge per internal support, including the root. -/
def productWork (w : V → ℚ) : JoinTree V → ℚ
  | .leaf _ => 0
  | .join l r => productWork w l + productWork w r + productMass w (l.leafSet ∪ r.leafSet)

def potential (x y : ℚ) : ℚ := (x - 1) * (y - 1) + 1

/-- Potential paid at the first join across the separator. -/
theorem projection_initial {x y : ℚ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    potential x y ≤ x * y ∧ (1 < x → 1 < y → potential x y < x * y) := by
  unfold potential
  constructor
  · linarith
  · intro hx' _
    linarith

/-- The actual extra price after projection is `r * u' * (v - 1)`, where `r` is
the ratio of the attachment dimension to the separator dimension. -/
theorem projection_step {r u u' v : ℚ} (hv : 1 ≤ v) (h : u' - u < r * u') :
    potential u' v - potential u v ≤ r * u' * (v - 1) ∧
    (1 < v → potential u' v - potential u v < r * u' * (v - 1)) := by
  rw [show potential u' v - potential u v = (u' - u) * (v - 1) by unfold potential; ring]
  exact ⟨mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hv),
    fun hv' => mul_lt_mul_of_pos_right h (sub_pos.mpr hv')⟩

namespace Projection

variable {G : Network V} {w : V → ℚ} {X Y A B C : Finset V} {t a b : JoinTree V}

private structure Cut (G : Network V) (w : V → ℚ) (X Y : Finset V) : Prop where
  disj : Disjoint X Y
  unique : (G.cross X Y).card = 1
  weights : ∀ v ∈ X ∪ Y, 1 ≤ w v

private theorem cross_subset (G : Network V) (ha : A ⊆ X) (hb : B ⊆ Y) :
    G.cross A B ⊆ G.cross X Y := by
  intro e he
  obtain ⟨he, h | h⟩ := mem_filter.mp he
  · exact mem_filter.mpr ⟨he, .inl ⟨ha h.1, hb h.2⟩⟩
  · exact mem_filter.mpr ⟨he, .inr ⟨ha h.1, hb h.2⟩⟩

private theorem Cut.flip (h : Cut G w X Y) : Cut G w Y X :=
  ⟨h.disj.symm, by rw [G.cross_comm, h.unique], by rw [union_comm]; exact h.weights⟩

private theorem Cut.mass (h : Cut G w X Y) (ha : A ⊆ X) : 1 ≤ productMass w A :=
  one_le_prod₀ fun v hv => h.weights v (mem_union_left _ (ha hv))

private theorem Cut.cross_eq (h : Cut G w X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hc : (G.cross A B).card = 1) : G.cross A B = G.cross X Y :=
  eq_of_subset_of_card_le (cross_subset G ha hb) (by rw [hc, h.unique])

/-- Once `A,B` use the separator, a disjoint piece `C` of `X` cannot touch `Y`. -/
private theorem Cut.avoid (h : Cut G w X Y) (hb : B ⊆ Y) (hc : C ⊆ X)
    (he : G.cross A B = G.cross X Y) (hd : Disjoint A C) : G.cross C Y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e hem
  have he' := cross_subset G hc (Subset.refl Y) hem
  rw [← he] at he'
  rcases (mem_filter.mp he').2 with h₁ | h₁ <;> rcases (mem_filter.mp hem).2 with h₂ | h₂
  · exact disjoint_left.mp hd h₁.1 h₂.1
  · exact disjoint_left.mp h.disj (hc h₂.1) (hb h₁.2)
  · exact disjoint_left.mp h.disj (hc h₂.1) (hb h₁.2)
  · exact disjoint_left.mp hd h₁.1 h₂.1

private def Bound (u v projected actual : ℚ) : Prop :=
  projected + potential u v ≤ actual ∧
  (1 < u → 1 < v → projected + potential u v < actual)

/-- The mixed case of the induction: the two projected plans still meet along the
separator, and the work lost by projection pays for the current potential. -/
private def Mixed (G : Network V) (w : V → ℚ) (X Y : Finset V) (t : JoinTree V) : Prop :=
  ∃ a b : JoinTree V, G.Valid a ∧ G.Valid b ∧ a.leafSet ⊆ X ∧ b.leafSet ⊆ Y ∧
    t.leafSet = a.leafSet ∪ b.leafSet ∧ G.cross a.leafSet b.leafSet = G.cross X Y ∧
    Bound (productMass w a.leafSet) (productMass w b.leafSet)
      (productWork w a + productWork w b) (productWork w t)

private theorem Mixed.flip (h : Mixed G w X Y t) : Mixed G w Y X t := by
  obtain ⟨a, b, va, vb, ha, hb, hs, he, hle, hlt⟩ := h
  refine ⟨b, a, vb, va, hb, ha, hs.trans (union_comm _ _), ?_, ?_⟩
  · rw [G.cross_comm, he, G.cross_comm]
  · unfold Bound
    rw [add_comm (productWork w b), show ∀ u v, potential u v = potential v u from
      fun u v => by unfold potential; rw [mul_comm]]
    exact ⟨hle, fun hv hu => hlt hu hv⟩

private theorem Mixed.swap (h : Mixed G w X Y (join a b)) : Mixed G w X Y (join b a) := by
  simpa only [Mixed, productWork, leafSet_join, union_comm b.leafSet a.leafSet,
    add_comm (productWork w b) (productWork w a)] using h

private theorem Cut.first (h : Cut G w X Y) (ht : G.Valid (join a b))
    (ha : a.leafSet ⊆ X) (hb : b.leafSet ⊆ Y) : Mixed G w X Y (join a b) := by
  obtain ⟨va, vb, hd, hc⟩ := ht
  refine ⟨a, b, va, vb, ha, hb, leafSet_join _ _, h.cross_eq ha hb hc, ?_⟩
  obtain ⟨hle, hlt⟩ := projection_initial (h.mass ha) (h.flip.mass hb)
  rw [productWork, show productMass w (a.leafSet ∪ b.leafSet) =
    productMass w a.leafSet * productMass w b.leafSet from prod_union hd]
  exact ⟨add_le_add_right hle _, fun hu hv => add_lt_add_right (hlt hu hv) _⟩

private theorem Bound.extend {u v p c : ℚ} (h : Bound u v p c) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (u' bill : ℚ) : Bound u' v (p + bill + u') (c + bill + u' * v) := by
  obtain ⟨hle, hlt⟩ := projection_step (u := u) (u' := u') (r := 1) hv (by linarith)
  constructor
  · linarith only [h.1, hle]
  · intro _ hv'
    linarith only [h.1, hlt hv']

private theorem Cut.extend (h : Cut G w X Y) (ht : G.Valid (join t a))
    (hm : Mixed G w X Y t) (ha : a.leafSet ⊆ X) : Mixed G w X Y (join t a) := by
  obtain ⟨x, y, vx, vy, hx, hy, hs, he, bound⟩ := hm
  obtain ⟨_, va, hd, hc⟩ := ht
  rw [hs, disjoint_union_left] at hd
  have empty : G.cross a.leafSet y.leafSet = ∅ := by
    apply subset_empty.mp
    exact (cross_subset G (Subset.refl _) hy).trans (h.avoid hy ha he hd.1).subset
  rw [hs, G.cross_union, G.cross_comm y.leafSet, empty, union_empty] at hc
  have hxa := union_subset hx ha
  have sep : Disjoint (x.leafSet ∪ a.leafSet) y.leafSet :=
    disjoint_of_subset_left hxa (disjoint_of_subset_right hy h.disj)
  have rearrange : t.leafSet ∪ a.leafSet = (x.leafSet ∪ a.leafSet) ∪ y.leafSet := by
    rw [hs, union_right_comm]
  refine ⟨join x a, y, ⟨vx, va, hd.1, hc⟩, vy, by rw [leafSet_join]; exact hxa, hy,
    by rw [leafSet_join, leafSet_join, rearrange], ?_, ?_⟩
  · rw [leafSet_join, G.cross_union, empty, union_empty, he]
  · rw [productWork, productWork, leafSet_join, rearrange,
      show productMass w ((x.leafSet ∪ a.leafSet) ∪ y.leafSet) =
        productMass w (x.leafSet ∪ a.leafSet) * productMass w y.leafSet from prod_union sep,
      add_right_comm _ (productMass w (x.leafSet ∪ a.leafSet)),
      add_right_comm (productWork w x) (productWork w a)]
    exact bound.extend (h.mass hx) (h.flip.mass hy) _ _

private theorem Cut.conflict (h : Cut G w X Y) (ha : Mixed G w X Y a)
    (hb : Mixed G w X Y b) (hd : Disjoint a.leafSet b.leafSet) : False := by
  obtain ⟨x, y, _, _, _, hy, hs, he, _⟩ := ha
  obtain ⟨x', y', _, _, hx', hy', hs', he', _⟩ := hb
  rw [hs, hs', disjoint_union_left, disjoint_union_right] at hd
  have hempty := h.avoid hy hx' he hd.1.1
  have hsub := cross_subset G (Subset.refl x'.leafSet) hy'
  rw [he', hempty] at hsub
  have := h.unique
  rw [subset_empty.mp hsub, card_empty] at this
  contradiction

private theorem Cut.project (h : Cut G w X Y) (vt : G.Valid t) (ht : t.leafSet ⊆ X ∪ Y) :
    t.leafSet ⊆ X ∨ t.leafSet ⊆ Y ∨ Mixed G w X Y t := by
  induction t with
  | leaf v =>
    simp only [leafSet_leaf, singleton_subset_iff, mem_union] at ht ⊢
    exact ht.imp_right Or.inl
  | join l r ihl ihr =>
    rw [leafSet_join, union_subset_iff] at ht
    have vr : G.Valid (join r l) :=
      ⟨vt.2.1, vt.1, vt.2.2.1.symm, by rw [G.cross_comm]; exact vt.2.2.2⟩
    rcases ihl vt.1 ht.1 with hl | hl | hl <;>
      rcases ihr vt.2.1 ht.2 with hr | hr | hr
    · exact .inl (by rw [leafSet_join]; exact union_subset hl hr)
    · exact .inr (.inr (h.first vt hl hr))
    · exact .inr (.inr (h.extend vr hr hl).swap)
    · exact .inr (.inr (h.flip.first vt hl hr).flip)
    · exact .inr (.inl (by rw [leafSet_join]; exact union_subset hl hr))
    · exact .inr (.inr (h.flip.extend vr hr.flip hl).flip.swap)
    · exact .inr (.inr (h.extend vt hl hr))
    · exact .inr (.inr (h.flip.extend vt hl.flip hr).flip)
    · exact (h.conflict hl hr vt.2.2.1).elim

private theorem recover_side (hd : Disjoint X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hs : X ∪ Y = A ∪ B) : A = X := by
  apply Subset.antisymm ha
  intro v hv
  have hv' : v ∈ A ∪ B := hs ▸ mem_union_left Y hv
  exact (mem_union.mp hv').resolve_right fun h => disjoint_left.mp hd hv (hb h)

private theorem nonempty_sides (hc : (G.cross X Y).card = 1) : X.Nonempty ∧ Y.Nonempty := by
  obtain ⟨e, he⟩ := card_eq_one.mp hc
  have hem : e ∈ G.cross X Y := he.symm ▸ mem_singleton_self e
  rcases (mem_filter.mp hem).2 with h | h <;> exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩

end Projection

/-- Every feasible plan projects to feasible plans on the two sides. The gap holds
without optimality, and is strict if both final side masses exceed one. -/
theorem product_projection {G : Network V} {w : V → ℚ} {X Y : Finset V} {t : JoinTree V}
    (hd : Disjoint X Y) (hc : (G.cross X Y).card = 1) (hw : ∀ v ∈ X ∪ Y, 1 ≤ w v)
    (ht : G.On t (X ∪ Y)) :
    ∃ a b, G.On a X ∧ G.On b Y ∧
      productWork w a + productWork w b + potential (productMass w X) (productMass w Y) ≤
        productWork w t ∧
      (1 < productMass w X → 1 < productMass w Y →
        productWork w a + productWork w b + potential (productMass w X) (productMass w Y) <
          productWork w t) := by
  have cut : Projection.Cut G w X Y := ⟨hd, hc, hw⟩
  have hxy := Projection.nonempty_sides hc
  rcases cut.project ht.1 ht.2.subset with h | h | h
  · obtain ⟨v, hv⟩ := hxy.2
    rw [ht.2] at h
    exact (disjoint_left.mp hd (h (mem_union_right X hv)) hv).elim
  · obtain ⟨v, hv⟩ := hxy.1
    rw [ht.2] at h
    exact (disjoint_left.mp hd hv (h (mem_union_left Y hv))).elim
  · obtain ⟨a, b, va, vb, ha, hb, hs, _, bound⟩ := h
    rw [ht.2] at hs
    have ea := Projection.recover_side hd ha hb hs
    have eb := Projection.recover_side hd.symm hb ha (by rw [union_comm Y, hs, union_comm])
    rw [ea, eb] at bound
    exact ⟨a, b, ⟨va, ea⟩, ⟨vb, eb⟩, bound⟩

namespace Network

variable {G : Network V} {D : ℕ} {X Y : Finset V} {a b t : JoinTree V}

/-- A positive common dimension; the normalization also works at dimension one. -/
def Uniform (G : Network V) (D : ℕ) : Prop := 0 < D ∧ ∀ e ∈ G.edges, G.dim e = D

/-- Singleton size divided by the square of the common dimension. This definition
retains every external bond, independently of the current subproblem. -/
def vertexMass (G : Network V) (D : ℕ) (v : V) : ℚ := G.size {v} / (D : ℚ) ^ 2

def normalizedWork (G : Network V) (D : ℕ) (t : JoinTree V) : ℚ := (G.work t : ℚ) / (D : ℚ) ^ 3

theorem Uniform.price (h : G.Uniform D) (hc : (G.cross X Y).card = 1) : G.price X Y = D := by
  obtain ⟨e, he⟩ := card_eq_one.mp hc
  have hem : e ∈ G.cross X Y := he.symm ▸ mem_singleton_self e
  exact (G.price_eq he).trans (h.2 e (mem_filter.mp hem).1)

/-- Global normalization by plan induction, without a degree count or a full-tree
assumption. The work identity includes every internal node, regardless of split. -/
theorem Uniform.normalization (h : G.Uniform D) (ht : G.Valid t) :
    (G.size t.leafSet : ℚ) = (D : ℚ) ^ 2 * productMass (G.vertexMass D) t.leafSet ∧
    (G.work t : ℚ) = (D : ℚ) ^ 3 * productWork (G.vertexMass D) t := by
  have hD : 0 < (D : ℚ) := by exact_mod_cast h.1
  induction t with
  | leaf v =>
    simp only [leafSet_leaf, productMass, prod_singleton, vertexMass, work, productWork,
      Nat.cast_zero, mul_zero, and_true]
    field_simp
  | join l r ihl ihr =>
    obtain ⟨vl, vr, hd, hc⟩ := ht
    obtain ⟨sl, wl⟩ := ihl vl
    obtain ⟨sr, wr⟩ := ihr vr
    have sm := G.size_mul hd
    rw [h.price hc] at sm
    have sm' : (G.size l.leafSet : ℚ) * G.size r.leafSet =
        (D : ℚ) ^ 2 * G.size (l.leafSet ∪ r.leafSet) := by exact_mod_cast sm
    rw [sl, sr] at sm'
    rw [leafSet_join]
    have size_eq : (G.size (l.leafSet ∪ r.leafSet) : ℚ) = (D : ℚ) ^ 2 *
        productMass (G.vertexMass D) (l.leafSet ∪ r.leafSet) := by
      apply mul_left_cancel₀ (show (D : ℚ) ^ 2 ≠ 0 by positivity)
      rw [← sm']
      unfold productMass
      rw [prod_union hd]
      ring
    refine ⟨size_eq, ?_⟩
    rw [work, productWork, h.price hc, Nat.cast_add, Nat.cast_add, Nat.cast_mul, wl, wr, size_eq]
    ring

theorem Uniform.work_eq (h : G.Uniform D) (ht : G.Valid t) :
    G.normalizedWork D t = productWork (G.vertexMass D) t := by
  have hD : 0 < (D : ℚ) := by exact_mod_cast h.1
  rw [normalizedWork, (h.normalization ht).2]
  field_simp

theorem Best.normalized_le (ha : G.Best a X) (ht : G.On t X) (D : ℕ) :
    G.normalizedWork D a ≤ G.normalizedWork D t := by
  unfold normalizedWork
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha.2 t ht) (by positivity)

/-- Centroid projection for the true optimum on each side and *any* plan on the
union, in particular an optimal one. The two sides need not cover the network. -/
theorem Uniform.projection (h : G.Uniform D) (hd : Disjoint X Y) (hc : (G.cross X Y).card = 1)
    (hw : ∀ v ∈ X ∪ Y, 1 ≤ G.vertexMass D v) (ha : G.Best a X) (hb : G.Best b Y)
    (ht : G.On t (X ∪ Y)) :
    let x := productMass (G.vertexMass D) X
    let y := productMass (G.vertexMass D) Y
    let cost := G.normalizedWork D a + G.normalizedWork D b + potential x y
    cost ≤ G.normalizedWork D t ∧ (1 < x → 1 < y → cost < G.normalizedWork D t) := by
  obtain ⟨p, q, hp, hq, hle, hlt⟩ := product_projection hd hc hw ht
  rw [← h.work_eq hp.1, ← h.work_eq hq.1, ← h.work_eq ht.1] at hle hlt
  have cheaper := add_le_add (ha.normalized_le hp D) (hb.normalized_le hq D)
  exact ⟨(add_le_add_left cheaper _).trans hle,
    fun hx hy => lt_of_le_of_lt (add_le_add_left cheaper _) (hlt hx hy)⟩

/-- Strict optimal-cost form on a residual tree with all vertex masses above one. -/
theorem Uniform.projection_strict (h : G.Uniform D) (hd : Disjoint X Y)
    (hc : (G.cross X Y).card = 1) (hw : ∀ v ∈ X ∪ Y, 1 < G.vertexMass D v)
    (ha : G.Best a X) (hb : G.Best b Y) (ht : G.Best t (X ∪ Y)) :
    G.normalizedWork D a + G.normalizedWork D b +
      potential (productMass (G.vertexMass D) X) (productMass (G.vertexMass D) Y) <
        G.normalizedWork D t := by
  have mass_gt (A : Finset V) (hne : A.Nonempty) (hs : A ⊆ X ∪ Y) :
      1 < productMass (G.vertexMass D) A := by
    simpa [productMass] using prod_lt_prod_of_nonempty₀ (s := A) (f := fun _ => (1 : ℚ))
      (g := G.vertexMass D) (by simp) (fun v hv => hw v (hs hv)) hne
  obtain ⟨hx, hy⟩ := Projection.nonempty_sides hc
  exact (h.projection hd hc (fun v hv => (hw v hv).le) ha hb ht.1).2
    (mass_gt X hx subset_union_left) (mass_gt Y hy subset_union_right)

/-- For an optimal root detaching `b` from `X ∪ Y` on the `Y` side, regard `X` as
the rest and `Y ∪ b.leafSet` as one branch. If the connector `Y` has mass at least
two, the branch outweighs the rest (so this cannot be a deep cut at a centroid).
Equally, regarding `X` as another branch and `Y` as the center, `X` has mass less
than twice that of the removed branch. -/
theorem Uniform.centroid_bounds (h : G.Uniform D) (hd : Disjoint X Y)
    (hc : (G.cross X Y).card = 1) (hz : (G.cross Y b.leafSet).card = 1)
    (ht : t.leafSet = X ∪ Y) (best : G.Best (join t b) (t.leafSet ∪ b.leafSet))
    (hw : ∀ v ∈ (X ∪ Y) ∪ b.leafSet, 1 ≤ G.vertexMass D v)
    (hy : 2 ≤ productMass (G.vertexMass D) Y) :
    let x := productMass (G.vertexMass D) X
    let y := productMass (G.vertexMass D) Y
    let z := productMass (G.vertexMass D) b.leafSet
    x < y * z ∧ x < 2 * z := by
  let w := G.vertexMass D
  have hxy : ∀ v ∈ X ∪ Y, 1 ≤ w v := fun v hv => hw v (mem_union_left _ hv)
  obtain ⟨vt, vb, dz, cz⟩ := best.1.1
  rw [ht] at dz cz
  have cut : Projection.Cut G w (X ∪ Y) b.leafSet := ⟨dz, cz, hw⟩
  have mz := cut.flip.mass (Subset.refl _)
  have htwo : 2 ≤ productMass w Y * productMass w b.leafSet := by
    simpa using mul_le_mul hy mz (by norm_num) (by linarith : 0 ≤ productMass w Y)
  by_cases hx : 1 < productMass w X
  · have noXZ : G.cross X b.leafSet = ∅ :=
      cut.avoid (Subset.refl _) subset_union_left
        (cut.cross_eq subset_union_right (Subset.refl _) hz) hd.symm
    obtain ⟨p, q, hp, hq, _, hlt⟩ :=
      product_projection hd hc hxy (show G.On t (X ∪ Y) from ⟨vt, ht⟩)
    obtain ⟨dx, dy⟩ := disjoint_union_left.mp dz
    have alt : G.On (join p (join q b)) (t.leafSet ∪ b.leafSet) := by
      refine ⟨⟨hp.1, ⟨hq.1, vb, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [hq.2]; exact dy
      · rw [hq.2]; exact hz
      · rw [hp.2, leafSet_join, hq.2, disjoint_union_right]; exact ⟨hd, dx⟩
      · rw [hp.2, leafSet_join, hq.2, G.cross_comm, G.cross_union, G.cross_comm b.leafSet,
          noXZ, union_empty, G.cross_comm, hc]
      · rw [leafSet_join, leafSet_join, hp.2, hq.2, ht, union_assoc]
    have opt := best.normalized_le alt D
    rw [h.work_eq best.1.1, h.work_eq alt.1, productWork, productWork, productWork, leafSet_join,
      ht, hp.2, hq.2, ← union_assoc, show productMass w (Y ∪ b.leafSet) =
        productMass w Y * productMass w b.leafSet from prod_union dy] at opt
    have gap : potential (productMass w X) (productMass w Y) <
        productMass w Y * productMass w b.leafSet := by
      linarith only [opt, hlt hx (by linarith)]
    unfold potential at gap
    constructor
    · linarith only [gap, mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy)]
    · by_contra! hbig
      linarith only [gap, mul_nonneg (sub_nonneg.mpr hbig)
        (sub_nonneg.mpr (show 1 ≤ productMass w Y by linarith)),
        mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr mz)]
  · constructor <;> linarith

end Network

/-! ## Local estimates for the two prices -/

/-- One attachment after the separator join. Even if `u` shrinks, its excess over
the projected attachment is nonnegative. It covers the change of potential strictly
when `v > 1`. The growth cap is needed only for a 2-attachment in the 3-round. -/
theorem binary_projection_step {D d u u' v : ℚ} (hD : 0 < D) (hu : 1 ≤ u)
    (hu' : 1 ≤ u') (hv : 1 ≤ v)
    (price : D ≤ d ∨ (D = 3 ∧ d = 2 ∧ u' ≤ 5 / 2 * u)) :
    let excess := d / D * (u' * v) - d / D * u'
    excess = d / D * u' * (v - 1) ∧ 0 ≤ excess ∧
    potential u' v - potential u v ≤ excess ∧
    (1 < v → potential u' v - potential u v < excess) := by
  have hd : 0 < d := by rcases price with h | ⟨_, h, _⟩ <;> linarith
  have step : u' - u < d / D * u' := by
    rcases price with h | ⟨rfl, rfl, h⟩
    · have hratio := (one_le_div hD).mpr h
      linarith [mul_le_mul_of_nonneg_right hratio (show 0 ≤ u' by linarith)]
    · linarith
  dsimp only
  rw [show d / D * (u' * v) - d / D * u' = d / D * u' * (v - 1) by ring]
  exact ⟨rfl, mul_nonneg (by positivity) (sub_nonneg.mpr hv), projection_step hv step⟩

/-- At a strong 2-separator, a last 3-attachment already covers the entire cost
of cutting the separator last. For a mass-one attachment the old potential plus
the excess of the last 2-attachment strictly exceeds that cost. -/
theorem binary_two_root {x y : ℚ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    x * y ≤ 3 / 2 * x * (y - 1) ∧ x * y < potential x y + x * (y - 1) := by
  have hxy := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  unfold potential
  constructor <;> linarith

/-- At a strong 3-separator, suppose the last attachment costs `d` and its
multiplier is at most `5/d`. The penultimate potential plus its excess strictly
exceeds the cost of the separator cut. Both `d = 2` and `d = 3` are covered. -/
theorem binary_three_root {x y u d : ℚ} (hx : 32 ≤ x) (hy : 32 ≤ y)
    (hd : 2 ≤ d) (hu : d * y / 5 ≤ u) :
    x * y < potential x u + d / 3 * y * (x - 1) := by
  have bound : 16 * y / 15 ≤ u + d / 3 * y := by
    linarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ y by linarith)]
  calc
    x * y < (x - 1) * (16 * y / 15 - 1) + 1 := by
      linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    _ ≤ potential x u + d / 3 * y * (x - 1) := by
      unfold potential
      linarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ x - 1 by linarith)]

end JoinOrder.TTN

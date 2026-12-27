import JoinOrderNext.TreeClsHardRatio
import JoinOrderNext.TreeClsHardValuation

namespace JoinOrder.TreeClsHard

open Finset StrongHardnessComplete QueryGraph
open scoped Classical
noncomputable section

/-! Lifted costs on unordered query edges and the pendant-multiplier promise. -/

variable {s n : ℕ} (m : NMTSInstance n) (f : Leg n → Fin s) (g M : ℚ)

/-- The selectivity attached to the unordered query edge. -/
def liftSelectivity (e : Finset (V s (Leg n))) : ℚ :=
  ∏ v ∈ e.filter (fun v => ∃ u ∈ e, edge f u v), liftFactor (m.bases s) (m.steps s) g M v

theorem lift_pair {x y} (h : edge f x y) :
    liftSelectivity m f g M {x, y} = liftFactor (m.bases s) (m.steps s) g M y := by
  have o := legOrientation (p := m.query f) (f := f) rfl
  change (∏ v ∈ ({x, y} : Finset _).filter (fun v => ∃ u ∈ ({x, y} : Finset _),
    (m.query f).Adj u v), _) = _
  rw [o.children_pair h, prod_singleton]

theorem lift_support {S : Finset (V s (Leg n))} (hg : 0 < g) (hM : 0 < M)
    (hc : ((queryGraph (lifted m f g M)).induce (↑S : Set (V s (Leg n)))).Connected) :
    (lifted m f g M).card S =
      M * g ^ signedCharge (m.query f) (legVertexMass m s) (legEdgeMass m f) S := by
  obtain ⟨z, hz, ht⟩ := exists_top_of_connected (p := lifted m f g M) (f := f) rfl hc
  have o := legOrientation (p := m.query f) (f := f) rfl
  rw [legEdgeMass, o.signedCharge_at _ _ hz ht]
  exact lift_rooted _ _ _ _ _ hg hM S z hz ht

theorem lift_on_all_subsets (S : Finset (V s (Leg n))) :
    (lifted m f g M).card S = (∏ v ∈ S, liftBase (m.bases s) g M v) *
      ∏ e ∈ edgesIn (queryEdges (lifted m f g M)) S, liftSelectivity m f g M e := by
  rw [prod_edgesIn_eq_prod_children (p := lifted m f g M) (f := f) rfl _ _
    (fun h => lift_pair m f g M h)]
  rfl

private theorem edge_child (e) (he : e ∈ queryEdges (lifted m f g M)) :
    ∃ y, liftSelectivity m f g M e = liftFactor (m.bases s) (m.steps s) g M y := by
  obtain ⟨x, y, _, hx | hy, rfl⟩ := mem_queryEdges.mp he
  · exact ⟨y, lift_pair m f g M hx⟩
  · rw [pair_comm]
    exact ⟨x, lift_pair m f g M hy⟩

/-- The receipt ties the integer bases and edge table of the standard floor-free
factorization to the very same primitives used in the attachment and rank proofs. -/
def LiftEncoding (N : ℕ) : Prop :=
  ∃ F : Factorization (lifted m f g M) (2 ^ bitBudget N),
    (∀ v, (F.base v : ℚ) = liftBase (m.bases s) g M v) ∧
      F.selectivity = liftSelectivity m f g M

theorem encode_ratio (hs : 0 < s) (hu : s ≤ n ^ 2) (r : Ratio (height m s)) :
    LiftEncoding m f r.value (amplitude m r) (Unary.bound n m.B) := by
  choose b hlo hhi heq using fun v => (bound_primitive m r hs hu v).1
  let p := lifted m f r.value (amplitude m r)
  have hfact (e) (he : e ∈ queryEdges p) :
      let t := liftSelectivity m f r.value (amplitude m r) e
      0 < t ∧ t ≤ 1 ∧ Small (2 ^ bitBudget (Unary.bound n m.B)) t := by
    obtain ⟨y, hy⟩ := edge_child m f _ _ e he
    simp only [hy]
    exact (bound_primitive m r hs hu y).2
  refine ⟨⟨b, liftSelectivity m f r.value (amplitude m r), fun v => ⟨hlo v, hhi v⟩, hfact, ?_⟩,
    heq, rfl⟩
  intro S
  simp only [heq, ← lift_on_all_subsets]
  exact (max_eq_right (lift_card_pos _ _ _ _ _ (zero_lt_one.trans r.large)
    (amplitude_pos m r) S).le).symm

def SmoothPrimitives : Prop :=
  (∀ v, smooth23 (liftBase (m.bases s) g M v)) ∧
    ∀ e ∈ queryEdges (lifted m f g M), smooth23 (liftSelectivity m f g M e)

theorem smooth_edges (r : Ratio (height m s)) (hr : r.smooth) :
    SmoothPrimitives m f r.value (amplitude m r) := by
  refine ⟨fun v => (smooth_primitive m r hr v).1, ?_⟩
  intro e he
  obtain ⟨y, hy⟩ := edge_child m f _ _ e he
  rw [hy]
  exact (smooth_primitive m r hr y).2

/-- `x` is on the existing side and `y` is attached. -/
def attachment (x y : V s (Leg n)) : ℚ :=
  liftBase (m.bases s) g M y * liftSelectivity m f g M {x, y}

theorem attachment_forward (hg : 0 < g) (hM : 0 < M) {x y} (h : edge f x y) :
    attachment m f g M x y = g ^ m.steps s y := by
  rw [attachment, lift_pair m f g M h, lift_forward _ _ _ _ hg hM]

theorem attachment_reverse (hg : 0 < g) (hM : 0 < M) {x y} (h : edge f x y) :
    attachment m f g M y x = g ^ ((m.bases s x : ℤ) + (m.steps s y - m.bases s y)) := by
  rw [attachment, pair_comm, lift_pair m f g M h, lift_attachment _ _ _ _ hg hM]

theorem attachment_cyclic (hg : 0 < g) (hM : 0 < M) {x y}
    (h : (queryGraph (lifted m f g M)).Adj x y) :
    ∃ k : ℤ, attachment m f g M x y = g ^ k := by
  rcases h.2 with he | he
  · exact ⟨_, attachment_forward m f g M hg hM he⟩
  · exact ⟨_, attachment_reverse m f g M hg hM he⟩

def pendantMultipliers : Set ℚ :=
  {q | ∃ x y, (queryGraph (lifted m f g M)).neighborSet y = {x} ∧ q = attachment m f g M x y}

theorem tip_neighbors (e : Leg n) :
    (queryGraph (lifted m f g M)).neighborSet (tip e) = {mid e} := by
  ext v
  change (tip e ≠ v ∧ (edge f (tip e) v ∨ edge f v (tip e))) ↔ v = mid e
  rcases v with i | ⟨a, b⟩
  · simp [tip, mid, edge]
  · cases b <;> simp [tip, mid, edge, eq_comm]

theorem pendant_nontrivial (hg : 1 < g) (hM : 0 < M) :
    ∃ q ∈ pendantMultipliers m f g M, 1 < q := by
  let i : Fin n := ⟨0, by have := m.hn; omega⟩
  let e : Leg n := (i, i)
  have he : edge f (mid e) (tip e) := by simp [mid, tip, edge]
  refine ⟨_, ⟨mid e, tip e, tip_neighbors m f g M e, rfl⟩, ?_⟩
  rw [attachment_forward m f g M (zero_lt_one.trans hg) hM he]
  change 1 < g ^ (m.Y e : ℤ)
  rw [zpow_natCast]
  exact one_lt_pow₀ hg (by unfold NMTSInstance.Y NMTSInstance.K; omega)

theorem pendant_rank (hg : 1 < g) (hM : 0 < M) :
    valuationRank (pendantMultipliers m f g M) = 1 := by
  refine valuationRank_one _ g hg ?_ (pendant_nontrivial m f g M hg hM)
  rintro _ ⟨x, y, h, rfl⟩
  have hxy : x ∈ (queryGraph (lifted m f g M)).neighborSet y := by simp [h]
  exact attachment_cyclic m f g M (zero_lt_one.trans hg) hM (SimpleGraph.Adj.symm hxy)

/-- If every port has a leg, only tips can be pendant. Both exact layouts are
surjective; a non-surjective layout could leave the first port pendant instead. -/
theorem pendant_is_tip (hf : Function.Surjective f) {x y : V s (Leg n)}
    (h : (queryGraph (lifted m f g M)).neighborSet y = {x}) :
    ∃ e, y = tip e ∧ x = mid e := by
  have unique (v : V s (Leg n)) (hne : y ≠ v) (ha : edge f y v ∨ edge f v y) : v = x := by
    have hv : v ∈ (queryGraph (lifted m f g M)).neighborSet y := ⟨hne, ha⟩
    simpa [h] using hv
  rcases y with i | ⟨e, b⟩
  · obtain ⟨e, he⟩ := hf i
    have hm := unique (mid e) (by simp [mid]) (Or.inl (by simp [mid, edge, he]))
    by_cases hs : 1 < s
    · let j : Fin s := if i.val = 0 then ⟨1, hs⟩ else ⟨i.val - 1, by omega⟩
      have hj : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        unfold j; split <;> simp <;> omega
      have hp := unique (port j) (by simp [port, Fin.ext_iff]; omega) hj
      have hh := hm.trans hp.symm
      simp [mid, port] at hh
    · have hn := m.hn
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have hleg (d : Leg n) : mid d = x :=
        unique _ (by simp [mid]) (.inl (by simp [mid, edge, Fin.ext_iff]; omega))
      have hh := (hleg (i₀, i₀)).trans (hleg (i₁, i₁)).symm
      simp [mid, i₀, i₁, Fin.ext_iff] at hh
  · cases b
    · have hm := unique (port (f e)) (by simp [port]) (.inr (by simp [edge, port]))
      have ht := unique (tip e) (by simp [tip]) (.inl (by simp [edge, tip]))
      have hh := hm.trans ht.symm
      simp [tip, port] at hh
    · exact ⟨e, rfl, (unique (mid e) (by simp [mid]) (.inr (by simp [edge, mid]))).symm⟩

theorem pendant_forward (hf : Function.Surjective f) (hg : 0 < g) (hM : 0 < M)
    {x y : V s (Leg n)} (h : (queryGraph (lifted m f g M)).neighborSet y = {x}) :
    attachment m f g M x y = g ^ m.steps s y := by
  obtain ⟨e, rfl, rfl⟩ := pendant_is_tip m f g M hf h
  exact attachment_forward m f g M hg hM (by simp [mid, tip, edge])

end
end JoinOrder.TreeClsHard

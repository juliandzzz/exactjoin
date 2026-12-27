import JoinOrderNext.CostCalibration
import JoinOrderNext.CostSufficiency

/-!
# Input separation from optimal triangle ties
-/

namespace JoinOrder.CostEquivalence

noncomputable section

variable {cap : Bool} {c : LocalCost} {H : ℚ → ℝ}

/-- Send the same output through both triangle comparisons. A sufficiently large
common third endpoint makes the third cherry non-improving for either row. -/
private theorem bridge (h : TriangleTie cap c) {x t y u v : ℚ}
    (hx : ValidTriple cap x y u) (ht : ValidTriple cap t y u)
    (hv : 0 < v) (hvmax : v ≤ u*u/y) :
    c x y u - c t y u = c x u v - c t u v := by
  obtain ⟨hxp, hy, hu, hcap⟩ := hx
  have htp := ht.1
  let f := v*y/(u*u)
  have hf : Factor cap f := by
    refine ⟨by unfold f; positivity, fun _ => ?_⟩
    apply (div_le_iff₀ (mul_pos hu hu)).mpr
    rw [one_mul]
    exact (le_div_iff₀ hy).mp hvmax
  let X := max (u/y) (max (u/(x*f)) (u/(t*f)))
  have hX : ValidTriple cap X y u :=
    ⟨lt_of_lt_of_le (div_pos hu hy) (le_max_left _ _), hy, hu,
      fun _ => (div_le_iff₀ hy).mp (le_max_left _ _)⟩
  have hxf : u ≤ x*X*f := by
    rw [mul_comm x X, mul_assoc]
    exact (div_le_iff₀ (mul_pos hxp hf.1)).mp ((le_max_left _ _).trans (le_max_right _ _))
  have htf : u ≤ t*X*f := by
    rw [mul_comm t X, mul_assoc]
    exact (div_le_iff₀ (mul_pos htp hf.1)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hroot : u*u*f/y = v := by unfold f; field_simp
  have h₁ := h x y X u f ⟨hxp, hy, hu, hcap⟩ hX hf hxf
  have h₂ := h t y X u f ht hX hf htf
  rw [hroot] at h₁ h₂
  linarith

private theorem next_valid {x y u v : ℚ} (h : ValidTriple cap x y u)
    (hv : 0 < v) (hvmax : v ≤ u*u/y) : ValidTriple cap x u v := by
  obtain ⟨hx, hy, hu, hc⟩ := h
  refine ⟨hx, hu, hv, fun hcap => hvmax.trans ?_⟩
  rw [div_le_iff₀ hy, mul_right_comm x u y]
  exact mul_le_mul_of_nonneg_right (hc hcap) hu.le

private theorem column_diff (h : TriangleTie cap c) {x t y w u : ℚ}
    (hx : ValidTriple cap x y u) (ht : ValidTriple cap t y u)
    (hxw : ValidTriple cap x w u) (htw : ValidTriple cap t w u) :
    c x y u - c t y u = c x w u - c t w u := by
  have hu := hx.2.2.1
  have hv := lt_min (div_pos (mul_pos hu hu) hx.2.1) (div_pos (mul_pos hu hu) hxw.2.1)
  exact (bridge h hx ht hv (min_le_left _ _)).trans (bridge h hxw htw hv (min_le_right _ _)).symm

/-- The first and last steps use a shared small root. The middle step changes
columns at that root. In particular no extension outside the cap is required. -/
theorem TriangleTie.row_diff (h : TriangleTie cap c) {x t y w u z : ℚ}
    (hx : ValidTriple cap x y u) (ht : ValidTriple cap t y u)
    (hxw : ValidTriple cap x w z) (htw : ValidTriple cap t w z) :
    c x y u - c t y u = c x w z - c t w z := by
  let v := min (u*u/y) (z*z/w)
  have hv : 0 < v := lt_min (div_pos (mul_pos hx.2.2.1 hx.2.2.1) hx.2.1)
    (div_pos (mul_pos hxw.2.2.1 hxw.2.2.1) hxw.2.1)
  rw [bridge h hx ht hv (min_le_left _ _), bridge h hxw htw hv (min_le_right _ _)]
  exact column_diff h (next_valid hx hv (min_le_left _ _)) (next_valid ht hv (min_le_left _ _))
    (next_valid hxw hv (min_le_right _ _)) (next_valid htw hv (min_le_right _ _))

private theorem potential (h : TriangleTie cap c) :
    ∃ P : ℚ → ℝ, ∀ x t y u, ValidTriple cap x y u → ValidTriple cap t y u →
      c x y u - c t y u = P x - P t := by
  let P (x : ℚ) := c x 1 (min x 1) - c 1 1 (min x 1)
  have hp (x z : ℚ) (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1) (hzx : z ≤ x) :
      c x 1 z - c 1 1 z = P x := by
    apply h.row_diff
    · exact ⟨hx, one_pos, hz, fun _ => by simpa using hzx⟩
    · exact ⟨one_pos, one_pos, hz, fun _ => by simpa using h1⟩
    · exact ⟨hx, one_pos, lt_min hx one_pos, fun _ => by simp⟩
    · exact ⟨one_pos, one_pos, lt_min hx one_pos, fun _ => by simp⟩
  refine ⟨P, fun x t y u hx ht => ?_⟩
  let m := min x (min t 1)
  have hm : 0 < m := lt_min hx.1 (lt_min ht.1 one_pos)
  have hmx : m ≤ x := min_le_left _ _
  have hmt : m ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hx1 : ValidTriple cap x 1 m := ⟨hx.1, one_pos, hm, fun _ => by simpa using hmx⟩
  have ht1 : ValidTriple cap t 1 m := ⟨ht.1, one_pos, hm, fun _ => by simpa using hmt⟩
  rw [h.row_diff hx ht hx1 ht1, ← hp x m hx.1 hm hm1 hmx, ← hp t m ht.1 hm hm1 hmt]
  ring

/-- Input separation: enlarge the first input, change the second, and shrink
the first. All three row comparisons are admissible even for capped factors. -/
theorem TriangleTie.separate (h : TriangleTie cap c) (hs : SymmetricCost c) :
    ∃ P H : ℚ → ℝ, ∀ x y z, ValidTriple cap x y z →
      normalize c P (fun _ => 0) x y z = H z := by
  obtain ⟨P, hp⟩ := potential h
  let d := normalize c P (fun _ => 0)
  have hd {x t y z} (hx : ValidTriple cap x y z) (ht : ValidTriple cap t y z) :
      d x y z = d t y z := by
    unfold d normalize gauge
    linarith [hp x t y z hx ht]
  have hsym : SymmetricCost d := hs.normalize _ _
  refine ⟨P, fun z => d z 1 z, fun x y z hv => ?_⟩
  let X := max (max x z) (max (z/y) (z/1))
  have hX : 0 < X := hv.1.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hy := hv.2.1
  have hz := hv.2.2.1
  have hXy : z ≤ X*y := (div_le_iff₀ hy).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hX1 : z ≤ X*1 := (div_le_iff₀ one_pos).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hXy' : ValidTriple cap X y z := ⟨hX, hy, hz, fun _ => hXy⟩
  have hyX : ValidTriple cap y X z := ⟨hy, hX, hz, fun _ => by rwa [mul_comm]⟩
  have h1X : ValidTriple cap 1 X z := ⟨one_pos, hX, hz, fun _ => by rwa [mul_comm]⟩
  have hX1' : ValidTriple cap X 1 z := ⟨hX, one_pos, hz, fun _ => hX1⟩
  have hz1 : ValidTriple cap z 1 z := ⟨hz, one_pos, hz, fun _ => by simp⟩
  change d x y z = d z 1 z
  rw [hd hv hXy', hsym X y z, hd hyX h1X, hsym 1 X z, hd hX1' hz1]

/-- Extract the slope sign from one strict comparison after the tied comparisons
have fixed the form up to affine parameters. -/
theorem triangle_classification (hs : SymmetricCost c) (h : TriangleTie cap c)
    (ho : OutsideTie cap c)
    (hstrict : ∃ (q : FactorizedProblem cap (Fin 3)) (t s : JoinTree (Fin 3)),
      IsValidPlan q.problem t ∧ IsValidPlan q.problem s ∧ COut q.problem t < COut q.problem s ∧
        planCost c q.problem t < planCost c q.problem s) : NodeForm cap c := by
  obtain ⟨P, H, he⟩ := h.separate hs
  have hm := (ho.normalize P (fun _ => 0)).midpoint (H := H) fun x y z hv _ => he x y z hv
  obtain ⟨a, d, ha⟩ := hm.affine
  let Φ (x : ℚ) := P x + d
  have hc : ∀ x y z, ValidTriple cap x y z → c x y z = a * z + Φ x + Φ y - Φ z := by
    intro x y z hv
    have hh := he x y z hv
    unfold normalize gauge at hh
    unfold Φ
    linarith [ha z hv.2.2.1]
  refine ⟨a, Φ, ?_, hc⟩
  obtain ⟨q, t, s, ht, hs, hlt, hcost⟩ := hstrict
  rw [nodeGauge_cost_on hc q.admissible ht, nodeGauge_cost_on hc q.admissible hs,
    add_lt_add_iff_right] at hcost
  have hcast : (COut q.problem t : ℝ) < COut q.problem s := Rat.cast_lt.mpr hlt
  exact lt_of_not_ge fun hneg => (not_le_of_gt hcost) (mul_le_mul_of_nonpos_left hcast.le hneg)

end
end JoinOrder.CostEquivalence

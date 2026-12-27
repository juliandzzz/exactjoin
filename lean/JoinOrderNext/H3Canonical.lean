import JoinOrderNext.H3Inventory

/-! # Realizing the direct charges by an ordered edge layout

Each arm runs on a private clock until delivery. The hub clock counts off deliveries,
then executes the omitted pairs in decreasing key order. The support at a clock tick
consists of the vertices already present there, including previously delivered arms.
-/

namespace JoinOrder.H3
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

private inductive Tick where
  | arm (a : Arm) (i : ℕ)
  | hub (i : ℕ)

private def Tick.before : Tick → Tick → Prop
  | .arm a i, .arm b j => a = b ∧ i ≤ j
  | .arm a _, .hub j => a.val ≤ j
  | .hub _, .arm _ _ => False
  | .hub i, .hub j => i ≤ j

private theorem Tick.refl (x : Tick) : x.before x := by
  cases x <;> simp [before]

private theorem Tick.trans {x y w : Tick} (h : x.before y) (g : y.before w) : x.before w := by
  cases x <;> cases y <;> cases w <;> simp [before, Fin.ext_iff] at * <;> omega

private theorem Tick.antisymm {x y : Tick} (h : x.before y) (g : y.before x) : x = y := by
  cases x <;> cases y <;> simp [before, Fin.ext_iff] at * <;> omega

private theorem Tick.comparable {x y w : Tick} (h : x.before y) (g : x.before w) :
    y.before w ∨ w.before y := by
  cases x <;> cases y <;> cases w <;> simp [before, Fin.ext_iff] at * <;> omega

variable (z : Mask n)

-- Slots 1 and 2 follow an anchor (slot 0) or form a deferred pair at the hub.
private def pairTick (j : J n) (r : ℕ) : Tick :=
  if z j then .arm j.2 (3 * j.1.val + r) else .hub (3 * (3 * n - key j) + r)

private def step : E n → Tick
  | .anchor j => .arm j.2 (3 * j.1.val)
  | .term a => .arm a (3 * n)
  | .del a => .hub a.val
  | .u j => pairTick z j 1
  | .v j => pairTick z j 2

private def arrival : V n → Tick
  | .seed a => .arm a 0
  | .anchor j => step z (.anchor j)
  | .term a => step z (.term a)
  | .hub => .hub 0
  | .u j => step z (.u j)
  | .v j => step z (.v j)

private def atTick (t : Tick) : Support n := univ.filter fun v => (arrival z v).before t

private def schedule : Sites n := fun e => atTick z (step z e)

private theorem mem_tick (v : V n) (t : Tick) :
    v ∈ atTick z t ↔ (arrival z v).before t := by simp [atTick]

private theorem step_injective : Function.Injective (step z) := by
  intro e f
  cases e <;> cases f <;> simp [step, pairTick] <;>
    (repeat' split) <;> (try simp [Prod.ext_iff, Fin.ext_iff, key]) <;> omega

private theorem tick_subset {x y : Tick} (h : x.before y) : atTick z x ⊆ atTick z y := by
  intro v hv
  exact (mem_tick z v y).mpr (Tick.trans ((mem_tick z v x).mp hv) h)

section

variable [NeZero n]

private theorem tick_closed (t : Tick) : Closed (atTick z t) := by
  constructor
  · intro j
    rw [mem_tick, mem_tick]
    apply Tick.trans
    unfold prev
    split <;> simp [arrival, step, Tick.before]
  · intro a
    rw [mem_tick, mem_tick]
    apply Tick.trans
    simp [arrival, step, last, Tick.before]
  · intro j
    rw [mem_tick, mem_tick]
    apply Tick.trans
    cases h : z j <;> simp [arrival, step, pairTick, h, Tick.before, key]
    omega
  · intro j
    rw [mem_tick, mem_tick]
    apply Tick.trans
    cases h : z j <;> simp [arrival, step, pairTick, h, Tick.before]
  · intro a
    rw [mem_tick, mem_tick]
    exact id

private theorem active_tick (e : E n) (t : Tick) :
    Active e (atTick z t) ↔ (step z e).before t := by
  have h := tick_closed z t
  cases e with
  | anchor j => exact (and_iff_right_of_imp (h.anchor j)).trans (mem_tick z (.anchor j) t)
  | term a => exact (and_iff_right_of_imp (h.term a)).trans (mem_tick z (.term a) t)
  | u j => exact (and_iff_right_of_imp (h.u j)).trans (mem_tick z (.u j) t)
  | v j => exact (and_iff_right_of_imp (h.v j)).trans (mem_tick z (.v j) t)
  | del a => cases t <;> simp [Active, E.left, E.right, mem_tick, arrival, step, Tick.before]

private theorem schedule_layout : Layout (schedule z) where
  self e := (active_tick z e _).mpr (Tick.refl _)
  down e f h := tick_subset z ((active_tick z e _).mp h)
  sep e f h g := step_injective z (Tick.antisymm ((active_tick z e _).mp h)
    ((active_tick z f _).mp g))
  lam e f h := by
    obtain ⟨v, h₁, h₂⟩ := not_disjoint_iff.mp h
    simp only [schedule, mem_tick, active_tick] at *
    exact Tick.comparable h₁ h₂

private theorem schedule_ordered : Ordered (schedule z) := by
  intro a b hab
  refine ⟨tick_subset z (show (step z (.del a)).before (step z (.del b)) from hab.le), ?_⟩
  intro h
  have ht : V.term b ∈ schedule z (.del b) := ((schedule_layout z).self (.del b)).2
  have := h ht
  simp only [schedule, mem_tick, arrival, step, Tick.before] at this
  exact hab.not_ge this

end

-- Only the first tick of a pair has its u vertex present but not its v vertex.
private theorem partial_iff (k : J n) (e : E n) :
    V.u k ∈ schedule z e ∧ V.v k ∉ schedule z e ↔ E.u k = e := by
  rw [← (step_injective z).eq_iff]
  unfold schedule
  cases step z e <;> cases h : z k <;>
    simp [mem_tick, arrival, step, pairTick, h, Tick.before, Fin.ext_iff] <;> omega

private theorem complete_anchor (j : J n) :
    Completed (schedule z (.anchor j)) = Input.prior z j := by
  ext k
  cases h : z k <;> simp [Completed, schedule, mem_tick, arrival, step, pairTick, h,
    Tick.before, Input.prior]
  omega

private theorem complete_term (a : Arm) :
    Completed (schedule z (.term a)) = Input.onArm z a := by
  ext k
  cases h : z k <;> simp [Completed, schedule, mem_tick, arrival, step, pairTick, h,
    Tick.before, Input.onArm]
  omega

private theorem complete_del (a : Arm) :
    Completed (schedule z (.del a)) = Input.hubPrior z a := by
  ext k
  cases h : z k <;> simp [Completed, schedule, mem_tick, arrival, step, pairTick, h,
    Tick.before, Input.hubPrior, key]
  omega

private theorem complete_u (j : J n) :
    Completed (schedule z (.u j)) = if z j then Input.prior z j else Input.unpaidPrior z j := by
  ext k
  cases hj : z j <;> cases hk : z k <;>
    simp [Completed, schedule, mem_tick, arrival, step, pairTick, hj, hk, Tick.before,
      Input.prior, Input.unpaidPrior] <;> unfold key <;> omega

private theorem complete_v (j : J n) :
    Completed (schedule z (.v j)) = insert j (Completed (schedule z (.u j))) := by
  ext k
  by_cases e : k = j
  · subst k
    simp [Completed, schedule, mem_tick, arrival, Tick.refl]
  · simp only [Prod.ext_iff, Fin.ext_iff] at e
    cases hj : z j <;> cases hk : z k <;>
      simp [Completed, schedule, mem_tick, arrival, step, pairTick, hj, hk, Tick.before,
        key, Prod.ext_iff, Fin.ext_iff] <;> omega

variable (p : Input n)

private theorem partial_site (e : E n) :
    p.partialPay (schedule z e) = match e with
      | .u j => p.c j - p.t j
      | _ => 1 := by
  cases e <;> simp [Input.partialPay, partial_iff]

private theorem next_tick (j : J n) :
    arrival z (nextV j) = .arm j.2 (3 * (j.1.val + 1)) := by
  unfold nextV
  split
  · rfl
  · simp [arrival, step]
    omega

-- The only open trunk edge on an arm identifies the current anchor.
private theorem boundary_arm (j : J n) (r : ℕ) (hr : r ≤ 2) :
    p.boundary (atTick z (.arm j.2 (3 * j.1.val + r))) = p.price j := by
  let S := atTick z (.arm j.2 (3 * j.1.val + r))
  have front (k : J n) : V.anchor k ∈ S ∧ nextV k ∉ S ↔ k = j := by
    simp only [S, mem_tick, next_tick]
    simp only [arrival, step, Tick.before, Prod.ext_iff, Fin.ext_iff]
    omega
  have term (a : Arm) : V.term a ∉ S := by
    simp [S, mem_tick, arrival, step, Tick.before]
    omega
  have hub : V.hub ∉ S := by simp [S, mem_tick, arrival, Tick.before]
  change p.boundary S = _
  simp [Input.boundary, front, term, hub]

private theorem boundary_term (a : Arm) :
    p.boundary (schedule z (.term a)) = p.M := by
  have front (k : J n) : ¬(V.anchor k ∈ schedule z (.term a) ∧ nextV k ∉ schedule z (.term a)) := by
    simp only [schedule, mem_tick, next_tick]
    simp only [arrival, step, Tick.before, Fin.ext_iff]
    omega
  simp only [Input.boundary, front, ite_false]
  simp [schedule, mem_tick, arrival, step, Tick.before]

private theorem boundary_hub (i : ℕ) :
    p.boundary (atTick z (.hub i)) = 64 * ∏ a : Arm, if a.val ≤ i then mu a else 1 := by
  have front (k : J n) : ¬(V.anchor k ∈ atTick z (.hub i) ∧ nextV k ∉ atTick z (.hub i)) := by
    simp only [mem_tick, next_tick]
    exact fun h => h.2 h.1
  simp only [Input.boundary, front, ite_false]
  simp [arrival, step, Tick.before, mem_tick]

private theorem boundary_del (a : Arm) :
    p.boundary (schedule z (.del a)) = hubPay a := by
  rw [schedule, step, boundary_hub, show (univ : Finset Arm) = {0, 1, 2} by decide]
  fin_cases a <;> norm_num [hubPay, mu]

private theorem boundary_after (i : ℕ) (hi : 2 ≤ i) :
    p.boundary (atTick z (.hub i)) = 1 := by
  have h (a : Arm) : a.val ≤ i := by omega
  rw [boundary_hub, show (univ : Finset Arm) = {0, 1, 2} by decide]
  norm_num [h, mu]

private theorem boundary_pair (j : J n) (r : ℕ) (hr : r ≤ 2) :
    p.boundary (atTick z (pairTick z j r)) = if z j then p.price j else 1 := by
  unfold pairTick
  split
  · exact boundary_arm z p j r hr
  · apply boundary_after
    unfold key
    omega

variable [NeZero n]

private theorem site_price (pr : p.Prices) (e : E n) :
    p.problem.card (schedule z e) = p.boundary (schedule z e) *
      p.scale (Completed (schedule z e)) * p.partialPay (schedule z e) :=
  pr.formula _ (tick_closed z _)

private theorem pair_price (pr : p.Prices) (j : J n) :
    p.problem.card (schedule z (.u j)) + p.problem.card (schedule z (.v j)) =
      p.optionPay z j := by
  have hu : p.boundary (schedule z (.u j)) = if z j then p.price j else 1 :=
    boundary_pair z p j 1 (by decide)
  have hv : p.boundary (schedule z (.v j)) = if z j then p.price j else 1 :=
    boundary_pair z p j 2 (by decide)
  have hn : j ∉ Completed (schedule z (.u j)) := by
    simp [Completed, ((partial_iff z j (.u j)).mpr rfl).2]
  have hs : p.scale (Completed (schedule z (.v j))) =
      p.t j * p.scale (Completed (schedule z (.u j))) := by
    rw [complete_v, Input.scale, prod_insert hn]
    rfl
  rw [site_price z p pr, site_price z p pr, hu, hv, hs, partial_site, partial_site, complete_u]
  cases hj : z j <;> simp [Input.optionPay, Input.anchorPay, hj] <;> ring

/-- Every mask is attained by a layout delivering arms in the prescribed order. -/
theorem Input.canonical (p : Input n) (pr : p.Prices) (z : Mask n) :
    ∃ s : Sites n, Layout s ∧ Ordered s ∧ p.bill s = p.direct z := by
  refine ⟨schedule z, schedule_layout z, schedule_ordered z, ?_⟩
  have ha (j : J n) : p.problem.card (schedule z (.anchor j)) = p.anchorPay z j := by
    have h : p.boundary (schedule z (.anchor j)) = p.price j := boundary_arm z p j 0 (by decide)
    simp [site_price z p pr, h, complete_anchor, partial_site, Input.anchorPay]
  have ht (a : Arm) : p.problem.card (schedule z (.term a)) = p.termPay z a := by
    simp [site_price z p pr, boundary_term, complete_term, partial_site, Input.termPay]
  have hd (a : Arm) : p.problem.card (schedule z (.del a)) = p.deliveryPay z a := by
    simp [site_price z p pr, boundary_del, complete_del, partial_site, Input.deliveryPay]
  rw [Input.bill, sum_E]
  simp only [ha, ht, hd, pair_price z p pr, Input.direct]

end
end JoinOrder.H3

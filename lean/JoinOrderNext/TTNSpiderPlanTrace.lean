import JoinOrderNext.TTNSpiderPlanNetwork

/-!
# Exact path correspondence for arbitrary binary plans

`Trace` reads siblings from the hub to the root and ignores child orientation. No
feasibility or work condition is built into it. For valid plans it produces a legal
route, every legal route is realizable, and its cost determines the work exactly.
-/

namespace JoinOrder.TTN.Spider

open Vertex Move Finset

variable {I : Type} [DecidableEq I]

inductive Trace : JoinTree (Vertex I) → List (Move I) → Prop
  | hub : Trace (.leaf .hub) []
  | snoc {l r t xs a} : Trace l xs → r.leafSet = operand a →
      (t = .join l r ∨ t = .join r l) → Trace t (xs ++ [a])

variable [Fintype I]

namespace Instance

variable (J : Instance I)

/-- Following the hub in any binary plan encounters only the three allowed siblings. -/
theorem trace_exists {t : JoinTree (Vertex I)} (hv : J.network.Valid t) (hh : hub ∈ t.leafSet) :
    ∃ xs, Trace t xs := by
  induction t with
  | leaf v =>
    obtain rfl := mem_singleton.mp (JoinTree.leafSet_leaf v ▸ hh : hub ∈ ({v} : Finset _))
    exact ⟨[], .hub⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hd, _⟩ := hv
    rw [JoinTree.leafSet_join] at hh
    rcases mem_union.mp hh with h | h
    · obtain ⟨xs, ht⟩ := ihl hl h
      obtain ⟨a, ha, _⟩ := J.branch hr (disjoint_left.mp hd h)
      exact ⟨_, .snoc ht ha (.inl rfl)⟩
    · obtain ⟨xs, ht⟩ := ihr hr h
      obtain ⟨a, ha, _⟩ := J.branch hl (disjoint_right.mp hd h)
      exact ⟨_, .snoc ht ha (.inr rfl)⟩

theorem realize {xs : List (Move I)} {X} (h : Route xs X) :
    ∃ t, J.network.On t X ∧ Trace t xs := by
  induction h with
  | nil => exact ⟨.leaf hub, ⟨trivial, JoinTree.leafSet_leaf _⟩, .hub⟩
  | @snoc xs X a h hd hr ih =>
    obtain ⟨l, ⟨hl, he⟩, ht⟩ := ih
    obtain ⟨r, ⟨hv, ha⟩, _⟩ := J.branch_exists a
    refine ⟨.join l r, ⟨⟨hl, hv, ?_, ?_⟩, ?_⟩, .snoc ht ha (.inl rfl)⟩
    · rwa [he, ha]
    · rw [he, ha, J.route_cross h hd hr, card_singleton]
    · rw [JoinTree.leafSet_join, he, ha]

private theorem orient {l r t : JoinTree (Vertex I)} (ho : t = .join l r ∨ t = .join r l)
    (hv : J.network.Valid t) : J.network.Valid (.join l r) ∧
    t.leafSet = l.leafSet ∪ r.leafSet ∧ J.network.work t = J.network.work (.join l r) := by
  rcases ho with rfl | rfl
  · exact ⟨hv, JoinTree.leafSet_join _ _, rfl⟩
  obtain ⟨hr, hl, hd, hc⟩ := hv
  refine ⟨⟨hl, hr, hd.symm, by rwa [J.network.cross_comm]⟩, ?_, ?_⟩
  · rw [JoinTree.leafSet_join, union_comm]
  · rw [Network.work, Network.work, J.network.price_comm, union_comm, add_comm (J.network.work r)]

omit [Fintype I] in
private theorem operand_inj : Function.Injective (@operand I _) := by
  intro a b h
  have hm (i : I) := Finset.ext_iff.mp h (mid i)
  have ht (i : I) := Finset.ext_iff.mp h (tip i)
  cases a <;> cases b <;> simp [operand] at hm ht ⊢ <;> grind

/-- The suffix argument strengthens induction: after a partial spine the remaining scaled
charges are multiplied by the current component size, not the initial hub size. -/
private theorem account {t : JoinTree (Vertex I)} {xs} (ht : Trace t xs) (hv : J.network.Valid t) :
    Route xs t.leafSet ∧ ∀ ys,
    (J.network.work t : ℚ) + (J.network.size t.leafSet : ℚ) * J.L * spineCost J.u J.ratings ys =
      (J.Z : ℚ) * spineCost J.u J.ratings (xs ++ ys) + ((xs.map J.bill).sum : ℚ) := by
  induction ht with
  | hub =>
    rw [JoinTree.leafSet_leaf]
    refine ⟨.nil, fun ys => ?_⟩
    simp [Network.work, ← Nat.cast_mul, J.hub_size]
  | @snoc l r t xs a _ ha ho ih =>
    obtain ⟨⟨hl, hr, hd, hc⟩, he, hw⟩ := J.orient ho hv
    obtain ⟨h, ih⟩ := ih hl
    have hn := disjoint_left.mp hd h.hub_mem
    obtain ⟨b, hb, wb⟩ := J.branch hr hn
    obtain rfl := operand_inj (ha.symm.trans hb)
    rw [ha] at hd hc he
    have hready := J.ready_of_cross hc
    rw [he]
    refine ⟨.snoc h hd hready, fun ys => ?_⟩
    have hp := J.network.price_eq (J.route_cross h hd hready)
    have hop := J.network.apply_attach hd 0
    rw [hp, J.move_op] at hop
    simp only [Op.apply, zero_add, Prod.mk.injEq] at hop
    specialize ih (a :: ys)
    rw [spineCost] at ih
    rw [hw, Network.work, wb, ha, hp, List.append_assoc, List.singleton_append]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Nat.cast_add, Nat.cast_mul]
    rw [← hop.2, ← hop.1]
    linarith only [ih]

def routeWork (xs : List (Move I)) : ℚ :=
  (J.Z : ℚ) * spineCost J.u J.ratings xs + ((xs.map J.bill).sum : ℚ)

theorem trace_work {t : JoinTree (Vertex I)} {xs} (ht : Trace t xs) (hv : J.network.Valid t) :
    Route xs t.leafSet ∧ (J.network.work t : ℚ) = J.routeWork xs := by
  obtain ⟨h, hw⟩ := J.account ht hv
  exact ⟨h, by simpa [routeWork, spineCost] using hw []⟩

/-- Exact support and work characterization, not just a one-way relaxation. -/
theorem route_iff (xs : List (Move I)) (X : Finset (Vertex I)) :
    Route xs X ↔ ∃ t, J.network.On t X ∧ Trace t xs ∧ (J.network.work t : ℚ) = J.routeWork xs := by
  constructor
  · intro h
    obtain ⟨t, hv, ht⟩ := J.realize h
    exact ⟨t, hv, ht, (J.trace_work ht hv.1).2⟩
  · rintro ⟨t, ⟨hv, rfl⟩, ht, _⟩
    exact (J.trace_work ht hv).1

end Instance

end JoinOrder.TTN.Spider

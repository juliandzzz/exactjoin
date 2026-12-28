import JoinOrderNext.BottleneckTree
import JoinOrderNext.FixedSmoothedRange

/-! Canonical tree and product semantics for parent-map gadgets. Every query
edge has exactly one child; there is no edge for the hub fixed point. -/

namespace JoinOrder.Bottleneck.TreeData

open Finset QueryGraph SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (d : TreeData V)

private theorem parent_adj (x : V) (hx : x ≠ d.hub) :
    (queryGraph d.problem).Adj x (d.parent x) :=
  ⟨fun h => (d.desc x hx).ne (congrArg d.depth h.symm), Or.inl ⟨hx, rfl⟩⟩

private theorem reaches_hub (x : V) : (queryGraph d.problem).Reachable x d.hub := by
  by_cases hx : x = d.hub
  · rw [hx]
  · exact (d.parent_adj x hx).reachable.trans (reaches_hub (d.parent x))
termination_by d.depth x
decreasing_by exact d.desc x hx

/-- Strict depth descent gives connectivity. The image of the non-root vertices
covers the edge set, so a connected graph cannot have any extra cycle edges. -/
theorem isTree : (queryGraph d.problem).IsTree := by
  classical
  have hc : (queryGraph d.problem).Connected :=
    { preconnected := fun x y => (d.reaches_hub x).trans (d.reaches_hub y).symm
      nonempty := ⟨d.hub⟩ }
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have he : (queryGraph d.problem).edgeFinset ⊆
      (univ.erase d.hub).image (fun x => s(x, d.parent x)) := by
    intro e h
    induction e using Sym2.ind with
    | _ x y =>
      have adj : (queryGraph d.problem).Adj x y := mem_edgeFinset.mp h
      rcases adj.2 with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact mem_image.mpr ⟨x, by simp [hx], rfl⟩
      · exact mem_image.mpr ⟨y, by simp [hy], Sym2.eq_swap⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Nat.add_le_add_right ((card_le_card he).trans card_image_le) 1
  rwa [card_erase_add_one (mem_univ _), card_univ, edgeFinset, Set.toFinset_card] at h

theorem mem_queryEdges_iff (e : Finset V) :
    e ∈ queryEdges d.problem ↔ ∃ x, x ≠ d.hub ∧ e = {x, d.parent x} := by
  constructor
  · intro he
    obtain ⟨x, y, _, h, rfl⟩ := mem_queryEdges.mp he
    rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, pair_comm _ _⟩
  · rintro ⟨x, hx, rfl⟩
    have ha := d.parent_adj x hx
    exact mem_queryEdges.mpr ⟨x, d.parent x, ha.1, ha.2, rfl⟩

omit [Fintype V] in
private theorem child_unique {x y : V} (hx : x ≠ d.hub) (hy : y ≠ d.hub)
    (he : ({x, d.parent x} : Finset V) = {y, d.parent y}) : x = y := by
  by_contra h
  have hxy : x ∈ ({y, d.parent y} : Finset V) := he ▸ mem_insert_self _ _
  have hyx : y ∈ ({x, d.parent x} : Finset V) := he.symm ▸ mem_insert_self _ _
  have ex := mem_singleton.mp ((mem_insert.mp hxy).resolve_left h)
  have ey := mem_singleton.mp ((mem_insert.mp hyx).resolve_left (Ne.symm h))
  have dx := d.desc x hx
  have dy := d.desc y hy
  rw [← ey] at dx
  rw [← ex] at dy
  exact (lt_asymm dx dy)

/-- Sum over possible child endpoints. Off the query edges the sum is zero. -/
def edgeLog (e : Finset V) : ℤ :=
  ∑ x ∈ e, if x ≠ d.hub ∧ e = {x, d.parent x} then d.q x - d.base x else 0

omit [Fintype V] in
theorem edgeLog_eq (x : V) (h : x ≠ d.hub) :
    d.edgeLog {x, d.parent x} = d.q x - d.base x := by
  unfold edgeLog
  rw [sum_eq_single_of_mem x (mem_insert_self _ _)]
  · simp [h]
  · intro y _ hne
    exact ite_eq_right fun hy => hne (d.child_unique h hy.1 hy.2).symm

private theorem induced_edges (S : Finset V) :
    edgesIn (queryEdges d.problem) S =
      (S.filter fun x => x ≠ d.hub ∧ d.parent x ∈ S).image (fun x => {x, d.parent x}) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hsub⟩ := mem_filter.mp he
    obtain ⟨x, hx, rfl⟩ := (d.mem_queryEdges_iff e).mp he
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hsub (by simp), hx, hsub (by simp)⟩, rfl⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨hx, hne, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(d.mem_queryEdges_iff _).mpr ⟨x, hne, rfl⟩,
      insert_subset hx (singleton_subset_iff.mpr hp)⟩

/-- The factorization holds on every support, including disconnected sets. -/
theorem logWeight_eq (S : Finset V) :
    Bottleneck.logWeight d.problem d.base d.edgeLog S = d.weight S := by
  have inj : Set.InjOn (fun x => ({x, d.parent x} : Finset V))
      ↑(S.filter fun x => x ≠ d.hub ∧ d.parent x ∈ S) := by
    intro x hx y hy
    exact d.child_unique (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  rw [logWeight, d.induced_edges, sum_image inj, sum_filter, ← sum_add_distrib, weight]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = d.hub
  · subst x; simp [d.atHub]
  · by_cases hp : d.parent x ∈ S <;> simp [hx, hp, d.edgeLog_eq x hx]

/-- Exact, unfloored rational product model for the same problem. -/
def factors : AlgebraComplete.Factors d.problem where
  base x := (2 : ℚ) ^ d.base x
  edge e := (2 : ℚ) ^ d.edgeLog e
  floor := 0
  base_nn x := (zpow_pos (by norm_num : (0 : ℚ) < 2) _).le
  edge_nn e _ := (zpow_pos (by norm_num : (0 : ℚ) < 2) _).le
  floor_nn := le_rfl
  formula S := by
    rw [logWeight_price, d.logWeight_eq, max_eq_right (zpow_pos (by norm_num) _).le]
    rfl

/-- Signed coefficients for the polynomial-range construction. -/
def coeff : FixedSmoothedRange.Coeff V ℤ := ⟨d.base, d.edgeLog⟩

theorem total_eq (S : Finset V) : FixedSmoothedRange.total d.problem d.coeff S = d.weight S :=
  d.logWeight_eq S

theorem shifted_total_eq {S : Finset V} (hc : FixedSmoothedRange.Connected d.problem S) :
    FixedSmoothedRange.total d.problem (FixedSmoothedRange.shift d.coeff) S = d.weight S + 1 := by
  rw [FixedSmoothedRange.support_shift d.isTree.isAcyclic hc, d.total_eq]

end JoinOrder.Bottleneck.TreeData

import JoinOrderNext.H3Inventory

/-! # The three-arm instance is a subcubic tree with strictly subunit factors. -/

namespace JoinOrder.H3
open Finset SimpleGraph QueryGraph
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem edge_count (n : ℕ) [NeZero n] : Fintype.card (E n) + 1 = Fintype.card (V n) := by
  rw [Fintype.card_congr vertexEquiv.symm, Fintype.card_option]

theorem vertices (n : ℕ) [NeZero n] : Fintype.card (V n) = 9 * n + 7 := by
  rw [← edge_count, Fintype.card_congr edgeEquiv]
  simp only [J, Arm, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

variable [NeZero n]

theorem edges_ne (e : E n) : e.left ≠ e.right := by
  cases e with
  | anchor j =>
    simp only [E.left, E.right, prev]
    split
    · simp
    · intro he
      have h := congrArg (fun k : J n => k.1.val) (V.anchor.inj he)
      dsimp at h
      omega
  | _ => simp [E.left, E.right]

private def ports : V n → Finset (V n)
  | .hub => univ.image V.term
  | .seed a => {.anchor (0, a)}
  | .anchor j => {prev j, nextV j, .u j}
  | .term a => {.anchor (last a), .hub}
  | .u j => {.anchor j, .v j}
  | .v j => {.u j}

private theorem ports_card (v : V n) : (ports v).card ≤ 3 := by
  cases v with
  | hub => exact card_image_le.trans (by simp [Arm])
  | anchor _ => exact card_le_three
  | term _ | u _ => exact card_le_two.trans (by decide)
  | seed _ | v _ => simp [ports]

private theorem ports_cover (e : E n) : e.right ∈ ports e.left ∧ e.left ∈ ports e.right := by
  cases e with
  | anchor j =>
    refine ⟨?_, mem_insert_self ..⟩
    obtain ⟨⟨i, hi⟩, a⟩ := j
    cases i with
    | zero => exact mem_singleton_self _
    | succ i =>
      apply mem_insert_of_mem
      have hn : nextV (n := n) (⟨i, by omega⟩, a) = .anchor (⟨i + 1, hi⟩, a) :=
        dite_eq_left hi
      exact mem_insert.mpr (.inl hn.symm)
  | term a =>
    have hn : nextV (last (n := n) a) = .term a := dite_eq_right (by simp [last]; omega)
    simp [E.left, E.right, ports, hn]
  | _ => simp [E.left, E.right, ports]

namespace Input
variable (p : Input n)

theorem degree (v : V n) : ((queryGraph p.problem).neighborSet v).ncard ≤ 3 := by
  have sub : (queryGraph p.problem).neighborSet v ⊆ (ports v : Set (V n)) := by
    intro w hw
    rcases (show (queryGraph p.problem).Adj v w from hw).2 with
      ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact (ports_cover e).1
    · exact (ports_cover e).2
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).trans_le (ports_card v))

private theorem edge_adj (e : E n) : (queryGraph p.problem).Adj e.left e.right :=
  ⟨edges_ne e, Or.inl ⟨e, rfl, rfl⟩⟩

private theorem seed_anchor (a : Arm) (i : Fin n) :
    (queryGraph p.problem).Reachable (.seed a) (.anchor (i, a)) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact (p.edge_adj (.anchor (⟨0, hi⟩, a))).reachable
  | succ i ih =>
    exact (ih (by omega)).trans (p.edge_adj (.anchor (⟨i + 1, hi⟩, a))).reachable

private theorem connected : (queryGraph p.problem).Connected := by
  let G := queryGraph p.problem
  have term (a : Arm) : G.Reachable .hub (.term a) := (p.edge_adj (.del a)).reachable
  have seed (a : Arm) : G.Reachable .hub (.seed a) :=
    ((term a).trans (p.edge_adj (.term a)).symm.reachable).trans
      (p.seed_anchor a (last (n := n) a).1).symm
  have anchor (j : J n) : G.Reachable .hub (.anchor j) :=
    (seed j.2).trans (p.seed_anchor j.2 j.1)
  have root (x : V n) : G.Reachable .hub x := by
    cases x with
    | hub => exact .refl _
    | seed a => exact seed a
    | anchor j => exact anchor j
    | term a => exact term a
    | u j => exact (anchor j).trans (p.edge_adj (.u j)).reachable
    | v j =>
      exact ((anchor j).trans (p.edge_adj (.u j)).reachable).trans (p.edge_adj (.v j)).reachable
  exact @SimpleGraph.Connected.mk _ G (fun x y => (root x).symm.trans (root y)) ⟨.hub⟩

/-- Connectivity supplies the lower edge bound, so coverage by the indexed edges suffices. -/
theorem tree : (queryGraph p.problem).IsTree := by
  let G := queryGraph p.problem
  let f : E n → G.edgeSet := fun e => ⟨s(e.left, e.right), p.edge_adj e⟩
  have surj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    induction t using Sym2.ind with
    | _ v w =>
      rcases (show G.Adj v w from ht).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, rfl⟩
      · exact ⟨e, Subtype.ext Sym2.eq_swap⟩
  refine isTree_iff_connected_and_card.mpr
    ⟨p.connected, le_antisymm ?_ p.connected.card_vert_le_card_edgeSet_add_one⟩
  apply (Nat.add_le_add_right (Nat.card_le_card_of_surjective f surj) 1).trans
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, edge_count]

omit [NeZero n] in
private theorem M_lt_B (h : p.Bounds) : p.M < p.B := by
  have hm : 1 ≤ p.M := by linarith [h.m]
  have hp : p.M ≤ p.M ^ 4 := le_self_pow₀ hm (by decide)
  unfold B
  linarith

private theorem unit_ratio {x y : ℚ} (hx : 0 < x) (hxy : x < y) :
    0 < x / y ∧ x / y < 1 :=
  ⟨div_pos hx (hx.trans hxy), (div_lt_one (hx.trans hxy)).mpr hxy⟩

private theorem scaled_ratio {x y z : ℚ} (hx : 0 < x) (hy : 1 < y) (hxz : x < z) :
    0 < x / y / z ∧ x / y / z < 1 :=
  unit_ratio (div_pos hx (zero_lt_one.trans hy)) ((div_lt_self hx hy).trans hxz)

theorem strict_factor (h : p.Bounds) (e : E n) : 0 < p.factor e ∧ p.factor e < 1 := by
  have hm := h.m
  have hb := p.M_lt_B h
  have h2 : 2 < p.B := by linarith
  cases e with
  | anchor j =>
    obtain ⟨hp, hq⟩ := h.price j
    simp only [factor]
    split
    · have hbb : p.B ≤ p.B ^ 2 := le_self_pow₀ (by linarith) (by decide)
      exact unit_ratio (zero_lt_one.trans hp) ((hq.trans h2).trans_le hbb)
    · exact scaled_ratio (zero_lt_one.trans hp) (h.price _).1 (hq.trans h2)
  | term a => exact scaled_ratio (by linarith : 0 < p.M) (h.price (last a)).1 hb
  | del a =>
    apply unit_ratio (x := mu a) (y := p.M) <;> unfold mu <;> split_ifs <;> linarith
  | u j =>
    have hc : p.c j ≤ p.C := single_le_sum (f := p.c)
      (fun i _ => by linarith [h.c i]) (mem_univ j)
    have hx : 0 ≤ p.X := sum_nonneg (f := p.x) fun i _ => by linarith [h.x i]
    have ht := h.t j
    apply unit_ratio (x := p.c j - p.t j) (y := p.B)
    · linarith [h.c j]
    · linarith [h.total, Nat.cast_nonneg (α := ℚ) n]
  | v j =>
    have ht := h.t j
    apply scaled_ratio (x := p.t j) (y := p.c j - p.t j) (z := p.B) <;> linarith [h.c j]

theorem integer_base {n : ℕ} [NeZero n] (p : Input n) (h : p.Bounds) (v : V n) :
    ∃ k : ℕ, 0 < k ∧ p.vertexBase v = k := by
  unfold vertexBase
  split
  · exact ⟨64, by decide, by norm_num⟩
  · let k : ℕ := 1000 * (100 * (2 + ⌊p.X + p.C⌋₊) ^ 4) ^ 4
    have hk : p.B = (k : ℚ) := by simp [B, M, k]
    have hp : (0 : ℚ) < k := by rw [← hk]; linarith [h.m, p.M_lt_B h]
    exact ⟨k, by exact_mod_cast hp, hk⟩

end Input

end
end JoinOrder.H3

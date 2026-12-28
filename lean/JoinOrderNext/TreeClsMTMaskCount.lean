import JoinOrderNext.TreeClsMTCoreState
import JoinOrderNext.TreeClsMTMasks

/-!
# Counting structural masks

A code chooses a connected core set, any subset of its outside boundary endpoints,
a terminal, a representative pendant cutoff and a bit. The decoding may include
infeasible masks; surjectivity onto the states being counted is enough.
-/

namespace JoinOrder.TreeClsMT

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {ord : V → ℕ}

private def cuts (G : Rooted V) (ord : V → ℕ) : Finset ℕ :=
  insert 0 (G.pend.image fun v => ord v + 1)

/-- Compress an arbitrary exclusive cutoff without assuming that ranks are dense or distinct. -/
private theorem cut_rep (h : s.Compact G ord) :
    ∃ K ∈ cuts G ord, ∃ τ, s.AtCut G ord K τ := by
  obtain ⟨H, τ, h⟩ := h
  suffices ∃ K ∈ cuts G ord, ∀ v ∈ G.pend, ord v < H ↔ ord v < K by
    obtain ⟨K, hK, he⟩ := this
    refine ⟨K, hK, τ, Eq.trans h ?_⟩
    unfold State.ofCut
    congr 2
    exact filter_congr fun v hv => by rw [he v hv]
  let low := G.pend.filter fun v => ord v < H
  by_cases hn : low.Nonempty
  · obtain ⟨x, hx, hm⟩ := low.exists_max_image ord hn
    obtain ⟨hxp, hxl⟩ := mem_filter.mp hx
    refine ⟨ord x + 1, mem_insert_of_mem (mem_image.mpr ⟨x, hxp, rfl⟩), ?_⟩
    intro v hv
    exact ⟨fun hl => Nat.lt_succ_of_le (hm v (mem_filter.mpr ⟨hv, hl⟩)),
      fun hl => lt_of_lt_of_le hl hxl⟩
  · refine ⟨0, mem_insert_self _ _, ?_⟩
    intro v hv
    exact iff_of_false (fun hl => hn ⟨v, mem_filter.mpr ⟨hv, hl⟩⟩) (Nat.not_lt_zero _)

private theorem decode_core (s : State V) (G : Rooted V) :
    (s.coreW G).map (Function.Embedding.subtype (fun v => v ∉ G.pend)) = s.W G := by
  rw [State.coreW, subtype_map, filter_true_of_mem]
  exact fun _ hv hp => (mem_sdiff.mp hv).2 (mem_union_right _ hp)

variable [Fintype V] {c : ℕ}

private def choices (G : Rooted V) (A : Finset G.CoreV) : Finset (Finset V) :=
  ((Core.boundary G.coreGraph A).image fun e => e.2.val).powerset

private theorem mem_choices (hs : s.Proper G) {t : JoinTree V} (ht : Oriented G t)
    (ha : apex t = s.t) (hl : t.leafSet = s.S) : s.J ∈ choices G (s.coreW G) := by
  apply mem_powerset.mpr
  intro j hj
  let v : G.CoreV := ⟨j, disjoint_left.mp hs.disj hj⟩
  obtain ⟨p, _, hp⟩ := hs.dummy_boundary ht ha hl (j := v) (mem_subtype.mpr hj)
  exact mem_image.mpr ⟨(p, v), hp, rfl⟩

private theorem card_choices (h : CoreBound G c) {A : Finset G.CoreV}
    (ha : Core.Connected G.coreGraph A) : (choices G A).card ≤ 2 ^ c := by
  rw [choices, card_powerset]
  exact Nat.pow_le_pow_right (by decide)
    (card_image_le.trans (Core.card_boundary_le h.tree h.two_le h.leaves ha))

/-- Number of structural states, counting all possible compact masks with an
oriented realization. No injectivity assumption on the pendant order is needed. -/
theorem CoreBound.card_states (h : CoreBound G c) (ord : V → ℕ) (R : Finset (State V))
    (hr : ∀ s ∈ R, s.Compact G ord ∧ s.Proper G ∧
      ∃ t, Oriented G t ∧ apex t = s.t ∧ t.leafSet = s.S) :
    R.card ≤ Fintype.card V ^ c * 2 ^ c * Fintype.card V * (Fintype.card V + 1) * 2 := by
  classical
  let regions := univ.filter (Core.Connected G.coreGraph)
  let shapes : Finset (Σ _ : Finset G.CoreV, Finset V) := regions.sigma (choices G)
  let codes := ((shapes ×ˢ (univ : Finset V)) ×ˢ cuts G ord) ×ˢ (univ : Finset Bool)
  have hregions : regions.card ≤ Fintype.card V ^ c :=
    (Core.card_connected_le h.tree h.two_le h.leaves).trans
      (Nat.pow_le_pow_left (Fintype.card_subtype_le _) c)
  have hshapes : shapes.card ≤ Fintype.card V ^ c * 2 ^ c := by
    unfold shapes
    rw [card_sigma]
    refine le_trans (sum_le_card_nsmul _ _ (2 ^ c) ?_) ?_
    · exact fun A ha => card_choices h (mem_filter.mp ha).2
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hregions
  have hcuts : (cuts G ord).card ≤ Fintype.card V + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_le_univ _)) 1)
  calc
    R.card ≤ codes.card := by
      apply card_le_card_of_surjOn fun (((⟨A, J⟩, t), H), τ) =>
        State.ofCut G ord t (A.map (Function.Embedding.subtype _)) J H τ
      intro s hs
      obtain ⟨hc, hp, t, ht, ha, hl⟩ := hr s hs
      obtain ⟨H, hH, τ, he⟩ := cut_rep hc
      have hw : s.coreW G ∈ regions := mem_filter.mpr ⟨mem_univ _, hp.core_connected ht ha hl⟩
      have hj : ⟨s.coreW G, s.J⟩ ∈ shapes := mem_sigma.mpr ⟨hw, mem_choices hp ht ha hl⟩
      refine ⟨(((⟨s.coreW G, s.J⟩, s.t), H), τ), ?_, ?_⟩
      · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hj, mem_univ _⟩, hH⟩, mem_univ _⟩
      · simpa only [decode_core] using Eq.symm he
    _ ≤ _ := by
      simp only [codes, card_product, card_univ, Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hshapes) hcuts)

end JoinOrder.TreeClsMT

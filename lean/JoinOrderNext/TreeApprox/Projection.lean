import JoinOrderNext.TreeApprox.Expansion

/-! # Edge projection and the local three-quarters inequality

Follow the unique branch still spanning the minimax edge. At the separating
join both projections are complete. On the way back up, glue each untouched
sibling to its side. We carry two lower bounds on the cost lost: the edge
pair charge, and (while the light side is intact) a telescoping bound. -/

namespace JoinOrder.TreeApprox

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B H X Y S : Finset V} {u v x y : V} {d : Factors p}

private theorem side (c : Cut p A B u v) (hg : (queryGraph p).IsAcyclic)
    {t : JoinTree V} (ht : On p S t) (hs : S ⊆ A ∪ B) (hn : ¬ (u ∈ S ∧ v ∈ S)) :
    S ⊆ A ∨ S ⊆ B := by
  induction t generalizing S with
  | leaf a =>
    rw [← ht.1, leafSet_leaf] at hs hn ⊢
    simpa only [singleton_subset_iff, mem_union] using hs
  | join l r ihl ihr =>
    obtain ⟨hl, hr, rfl, _, ⟨x, hx, y, hy, hxy⟩, _⟩ := joinChildren ht
    obtain ⟨hsl, hsr⟩ := union_subset_iff.mp hs
    rcases ihl hl hsl (fun h => hn ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩) with a | a <;>
      rcases ihr hr hsr (fun h => hn ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩) with b | b
    · exact .inl (union_subset a b)
    · obtain ⟨rfl, rfl⟩ := c.unique hg (a hx) (b hy) hxy
      exact (hn ⟨mem_union_left _ hx, mem_union_right _ hy⟩).elim
    · obtain ⟨rfl, rfl⟩ := c.unique hg (b hy) (a hx) hxy.symm
      exact (hn ⟨mem_union_right _ hy, mem_union_left _ hx⟩).elim
    · exact .inr (union_subset a b)

private def Projects (p : Problem V) (A B : Finset V) (u v : V) (S : Finset V) (q : ℚ) : Prop :=
  ∃ (X Y : Finset V) (l r : JoinTree V), X ⊆ A ∧ Y ⊆ B ∧ X ∪ Y = S ∧ On p X l ∧ On p Y r ∧
    p.card {u,v} ≤ q - COut p l - COut p r ∧
    (X = A → p.card S - max 0 (p.card A - p.card {u,v}) ≤ q - COut p l - COut p r)

variable {L R : Finset V} {s t : JoinTree V}

/-- The selected edge itself disappears from both projections. -/
private theorem separate (h : Expanding d) (c : Cut p A B u v)
    (hl : On p L s) (hr : On p R t) (hd : Disjoint L R)
    (hs : L ∪ R ⊆ A ∪ B) (hu : u ∈ L) (hv : v ∈ R) :
    Projects p A B u v (L ∪ R) (p.card (L ∪ R) + COut p s + COut p t) := by
  have la := (side c h.forest hl (subset_union_left.trans hs)
    (fun e => disjoint_left.mp hd e.2 hv)).resolve_right
      (fun hb => disjoint_left.mp c.dis c.fst (hb hu))
  have rb := (side c h.forest hr (subset_union_right.trans hs)
    (fun e => disjoint_left.mp hd hu e.1)).resolve_left
      (fun ha => disjoint_left.mp c.dis (ha hv) c.snd)
  have edge : Cut p L R u v := ⟨⟨_, hl⟩, ⟨_, hr⟩, hd, hu, hv, c.link⟩
  have le := h.mono edge.pair.whole edge.whole (union_subset_union
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv))
  rw [singleton_union] at le
  refine ⟨_, _, _, _, la, rb, rfl, hl, hr, by linarith, fun _ => ?_⟩
  linarith [le_max_left (0:ℚ) (p.card A - p.card {u,v})]

/-- Unary suppression along the spine. A sibling on A ends telescoping; a
sibling on B extends it via `Expanding.keep`. -/
private theorem peel (h : Expanding d) (c : Cut p A B u v) (best : Best p A B)
    (g : Cut p L R x y) (hr : On p R t) (hs : R ⊆ A ∪ B) (hu : u ∈ L) (hv : v ∈ L)
    {q : ℚ} (ih : Projects p A B u v L q) :
    Projects p A B u v (L ∪ R) (p.card (L ∪ R) + q + COut p t) := by
  obtain ⟨X, Y, l, r, ha, hb, he, hl, hy, hp, ht⟩ := ih
  have hx : x ∈ X ∪ Y := he.symm ▸ g.fst
  have dx : Disjoint X R := g.dis.mono_left (he ▸ subset_union_left)
  have dy : Disjoint Y R := g.dis.mono_left (he ▸ subset_union_right)
  rcases side c h.forest hr hs (fun e => disjoint_left.mp g.dis hu e.1) with hra | hrb
  · have xX := (mem_union.mp hx).resolve_right (fun hxy =>
      disjoint_left.mp g.dis hu ((c.unique h.forest (hra g.snd) (hb hxy) g.link.symm).1 ▸ g.snd))
    have z : Cut p X R x y := ⟨⟨_, hl⟩, ⟨_, hr⟩, dx, xX, g.snd, g.link⟩
    have eq : X ∪ R ∪ Y = L ∪ R := by rw [union_right_comm, he]
    have hxle := h.mono z.whole g.whole (union_subset_union (he ▸ subset_union_left) Subset.rfl)
    refine ⟨_, _, _, _, union_subset ha hra, hb, eq, glue z.legal hl hr, hy, ?_, ?_⟩
    · rw [COut_join, hl.1, hr.1]
      linarith
    · intro heq
      rw [COut_join, hl.1, hr.1, heq]
      linarith [le_max_right (0:ℚ) (p.card A - p.card {u,v})]
  · have xY := (mem_union.mp hx).resolve_left (fun hxx =>
      disjoint_left.mp g.dis hv ((c.unique h.forest (ha hxx) (hrb g.snd) g.link).2 ▸ g.snd))
    have z : Cut p Y R x y := ⟨⟨_, hy⟩, ⟨_, hr⟩, dy, xY, g.snd, g.link⟩
    have eq : X ∪ (Y ∪ R) = L ∪ R := by rw [← union_assoc, he]
    have hyle := h.mono z.whole g.whole (union_subset_union (he ▸ subset_union_right) Subset.rfl)
    refine ⟨_, _, _, _, ha, union_subset hb hrb, eq, hl, glue z.legal hy hr, ?_, ?_⟩
    · rw [COut_join, hy.1, hr.1]
      linarith
    · rintro rfl
      have hvY := (mem_union.mp (show v ∈ X ∪ Y from he.symm ▸ hv)).resolve_left
        (fun hX => disjoint_left.mp c.dis hX c.snd)
      have keep := h.keep c best z (union_subset hb hrb) hvY
      rw [he] at keep
      rw [COut_join, hy.1, hr.1]
      linarith [ht rfl]

private theorem project (h : Expanding d) (c : Cut p A B u v) (best : Best p A B)
    (ht : On p S t) (hs : S ⊆ A ∪ B) (hu : u ∈ S) (hv : v ∈ S) :
    Projects p A B u v S (COut p t) := by
  induction t generalizing S with
  | leaf a =>
    rw [← ht.1, leafSet_leaf, mem_singleton] at hu hv
    exact (c.adj.ne (hu.trans hv.symm)).elim
  | join l r ihl ihr =>
    obtain ⟨hl, hr, rfl, hd, ⟨x, hx, y, hy, hxy⟩, hL, hR⟩ := joinChildren ht
    have g : Cut p l.leafSet r.leafSet x y := ⟨hL, hR, hd, hx, hy, hxy⟩
    obtain ⟨hsl, hsr⟩ := union_subset_iff.mp hs
    rw [COut_join]
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact peel h c best g hr hsr hu hv (ihl hl hsl hu hv)
    · exact separate h c hl hr hd hs hu hv
    · rw [union_comm, add_right_comm]
      exact separate h c hr hl hd.symm (union_subset hsr hsl) hu hv
    · rw [union_comm, add_right_comm]
      exact peel h c best g.symm hl hsl hu hv (ihr hr hsr hu hv)

/-- Local loss D ≥ 3c/4, with both restrictions valid in the original problem. -/
theorem projection_loss (h : Expanding d) (c : Cut p A B u v) (best : Best p A B)
    (ht : On p (A ∪ B) t) :
    ∃ l r, On p A l ∧ On p B r ∧
      3 * p.card (A ∪ B) ≤ 4 * (COut p t - COut p l - COut p r) := by
  obtain ⟨X, Y, l, r, hx, hy, he, hl, hr, _, hcost⟩ := project h c best ht Subset.rfl
    (mem_union_left _ c.fst) (mem_union_right _ c.snd)
  have eqX : X = A := Subset.antisymm hx fun a ha =>
    (mem_union.mp (show a ∈ X ∪ Y from he.symm ▸ mem_union_left _ ha)).resolve_right
      (fun h => disjoint_left.mp c.dis ha (hy h))
  have eqY : Y = B := Subset.antisymm hy fun a ha =>
    (mem_union.mp (show a ∈ X ∪ Y from he.symm ▸ mem_union_right _ ha)).resolve_left
      (fun h => disjoint_left.mp c.dis (hx h) ha)
  subst X Y
  refine ⟨_, _, hl, hr, ?_⟩
  have factor : 4 * max 0 (p.card A - p.card {u,v}) ≤ p.card (A ∪ B) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 4), max_le_iff]
    refine ⟨by simpa using (h.pos (A ∪ B)).le, ?_⟩
    apply le_of_mul_le_mul_right _ (h.pos (A ∪ B))
    nlinarith [sq_nonneg (p.card (A ∪ B) - 2 * p.card A), h.pair_product c,
      mul_le_mul_of_nonneg_left (card_le_of_key best.1) (h.pos A).le]
  linarith [hcost rfl]

end JoinOrder.TreeApprox

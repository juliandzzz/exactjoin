import JoinOrderNext.TreeApprox.Projection

/-! # The minimax lexicographic algorithm

`Greedy` is the recursive specification. Its existence proof uses finite
minimization. The approximation holds for every choice among tied minima. -/

namespace JoinOrder.TreeApprox

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B H X Y S : Finset V} {u v x y : V} {d : Factors p}

inductive Greedy (p : Problem V) : Finset V → JoinTree V → Prop where
  | leaf (a : V) : Greedy p {a} (.leaf a)
  | join {A B : Finset V} {u v : V} {l r : JoinTree V} (c : Cut p A B u v)
      (best : Best p A B) (left : Greedy p A l) (right : Greedy p B r) :
      Greedy p (A ∪ B) (.join l r)

theorem Greedy.on {t : JoinTree V} (ht : Greedy p H t) : On p H t := by
  induction ht with
  | leaf a => exact ⟨rfl, by simp, trivial⟩
  | join c _ _ _ hl hr => exact glue c.legal hl hr

private theorem choose (h : Legal p H X Y) :
    ∃ A B u v, A ∪ B = H ∧ Cut p A B u v ∧ Best p A B := by
  classical
  let cuts := univ.filter (fun z : Finset V × Finset V => Legal p H z.1 z.2)
  let val := fun z : Finset V × Finset V => max (key p z.1) (key p z.2)
  obtain ⟨⟨A, B⟩, hab, hmin⟩ := cuts.exists_min_image val
    ⟨(X,Y), mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨he, hd, ⟨u, hu, v, hv, huv⟩, ha, hb⟩ := (mem_filter.mp hab).2
  have c : Cut p A B u v := ⟨ha, hb, hd, hu, hv, huv⟩
  have bound : ∀ L R, Legal p H L R →
      max (key p A) (key p B) ≤ max (key p L) (key p R) :=
    fun L R h => hmin (L,R) (mem_filter.mpr ⟨mem_univ _, h⟩)
  rcases le_total (key p A) (key p B) with le | le
  · refine ⟨A, B, u, v, he, c, le, fun L R hc => ?_⟩
    exact (le_max_right _ _).trans (bound L R (he ▸ hc))
  · have eq : B ∪ A = H := (union_comm ..).trans he
    refine ⟨B, A, v, u, eq, c.symm, le, fun L R hc => ?_⟩
    exact (le_max_left _ _).trans (bound L R (eq ▸ hc))

theorem greedy_exists (hs : ∃ t, On p H t) : ∃ t, Greedy p H t := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | h n ih =>
    obtain ⟨t, ht⟩ := hs
    cases t with
    | leaf a => rw [← ht.1, leafSet_leaf]; exact ⟨_, .leaf a⟩
    | join l r =>
      obtain ⟨A, B, u, v, rfl, c, best⟩ := choose (joinChildren ht).2.2
      obtain ⟨he, ha, hb⟩ := legalCard c.legal
      obtain ⟨l, hl⟩ := ih A.card (by omega) c.left rfl
      obtain ⟨r, hr⟩ := ih B.card (by omega) c.right rfl
      exact ⟨_, .join c best hl hr⟩

theorem Greedy.bound (h : Expanding d) {s t : JoinTree V} (hs : Greedy p H s)
    (ht : On p H t) : COut p s ≤ 4 / 3 * COut p t := by
  induction hs generalizing t with
  | leaf a =>
    rw [COut_leaf]
    exact mul_nonneg (by norm_num) (costNonneg p d.card_nn t)
  | join c best sl sr ihl ihr =>
    obtain ⟨l, r, hl, hr, hcost⟩ := projection_loss h c best ht
    rw [COut_join, sl.on.1, sr.on.1]
    linarith [ihl hl, ihr hr]

/-- Uniform expansion: a full minimax plan exists and satisfies the 4/3
guarantee against *every* valid competitor, in particular any optimum. -/
theorem uniformly_expanding (d : Factors p) (hg : (queryGraph p).IsTree)
    (hz : d.floor = 0) (hb : ∀ i, 0 < d.base i) (he : ∀ e ∈ queryEdges p, 0 < d.edge e)
    (hq : ∀ i j, (queryGraph p).Adj i j → 1 ≤ d.q j i) :
    ∃ t, Greedy p univ t ∧ IsValidPlan p t ∧
      ∀ s, IsValidPlan p s → COut p t ≤ 4 / 3 * COut p s := by
  obtain ⟨t, ht⟩ := greedy_exists (fullPlan hg.connected)
  have h : Expanding d := ⟨hg.isAcyclic, hz, hb, he, hq⟩
  exact ⟨t, ht, on_univ_iff_valid.mp ht.on, fun _ hs => ht.bound h (on_univ_iff_valid.mpr hs)⟩

end JoinOrder.TreeApprox

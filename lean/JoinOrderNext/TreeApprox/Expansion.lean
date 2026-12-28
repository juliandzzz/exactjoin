import JoinOrderNext.TreeCuts

/-! # Connected cuts in expanding product trees

A cut in a residual subtree can be extended to a cut in the original support.
This lets minimax optimality bound the multiplier of *any* branch subsequently
peeled on the heavier side, even if some of that branch is already gone. -/

namespace JoinOrder.TreeApprox

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {A B H X Y S : Finset V} {u v x y : V} {d : Factors p}

/-- Floor-free products with expansion in both directions of every query edge. -/
structure Expanding (d : Factors p) : Prop where
  forest : (queryGraph p).IsAcyclic
  zero : d.floor = 0
  base : ∀ i, 0 < d.base i
  edge : ∀ e ∈ queryEdges p, 0 < d.edge e
  expand : ∀ i j, (queryGraph p).Adj i j → 1 ≤ d.q j i

namespace Expanding

theorem raw (h : Expanding d) (S : Finset V) : p.card S = d.raw S := by
  rw [d.card_eq, h.zero, max_eq_right (d.raw_nn S)]

theorem pos (h : Expanding d) (S : Finset V) : 0 < p.card S := by
  rw [h.raw]
  exact mul_pos (prod_pos fun i _ => h.base i) (prod_pos fun e he => h.edge e (mem_filter.mp he).1)

theorem singleton (h : Expanding d) (i : V) : p.card {i} = d.base i := by
  rw [h.raw, Factors.raw, edgesIn_singleton (fun _ he => (queryEdges_card he).ge)]
  simp

theorem product (h : Expanding d) (c : Cut p A B u v) :
    p.card (A ∪ B) = p.card A * p.card B * d.edge {u, v} := c.product d h.zero h.forest

theorem mono (h : Expanding d) (ha : ∃ t, On p A t) (hb : ∃ t, On p B t) (hs : A ⊆ B) :
    p.card A ≤ p.card B := by
  suffices (∃ t, On p B t) ∧ p.card A ≤ p.card B from this.2
  refine grow (P := fun T => (∃ t, On p T t) ∧ p.card A ≤ p.card T)
    (connectedOn ha) (connectedOn hb) hs ⟨ha, le_rfl⟩ ?_
  rintro T a b _ _ _ ha hb hab ⟨ht, hle⟩
  have c : Cut p T {b} a b := ⟨ht, ⟨.leaf b, rfl, by simp, trivial⟩,
    disjoint_singleton_right.mpr hb, ha, by simp, hab.2⟩
  rw [← union_singleton, h.product c, h.singleton, mul_assoc, pair_comm a b]
  exact ⟨c.whole, hle.trans (le_mul_of_one_le_right (h.pos _).le (h.expand a b c.adj))⟩

end Expanding

/-- Singleton keys are their uncharged, possibly gauge-adjusted, products. -/
def key (p : Problem V) (S : Finset V) : Lex (ℚ × ℕ) := toLex (p.card S, S.card)

theorem card_le_of_key (h : key p A ≤ key p B) : p.card A ≤ p.card B := by
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

/-- We orient a minimax cut with its lighter key first. -/
def Best (p : Problem V) (A B : Finset V) : Prop :=
  key p A ≤ key p B ∧ ∀ X Y, Legal p (A ∪ B) X Y → key p B ≤ max (key p X) (key p Y)

theorem Expanding.key_lt (h : Expanding d) (ha : ∃ t, On p A t) (hb : ∃ t, On p B t)
    (hs : A ⊂ B) : key p A < key p B := by
  rcases (h.mono ha hb hs.1).lt_or_eq with hlt | he
  · exact Prod.Lex.lt_iff.mpr (.inl hlt)
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨he, card_lt_card hs⟩)

/-- As long as A is intact, peeling Y on the B-side leaves a product at least
as large as the old projection to B. The alternative cut is evaluated on ALL
of B, not just the current residual X ∪ Y. -/
theorem Expanding.keep (h : Expanding d) (c : Cut p A B u v) (best : Best p A B)
    (g : Cut p X Y x y) (hs : X ∪ Y ⊆ B) (hv : v ∈ X) :
    p.card (X ∪ Y) ≤ p.card (A ∪ X) := by
  obtain ⟨L, R, he, z, hxl, hyr⟩ := g.extend (connectedOn c.right) hs
  have hl : L ⊆ B := he ▸ subset_union_left
  have hr : R ⊆ B := he ▸ subset_union_right
  have alt : Cut p A L u v :=
    ⟨c.left, z.left, c.dis.mono_right hl, c.fst, hxl hv, c.link⟩
  have whole : Cut p (A ∪ L) R x y :=
    ⟨alt.whole, z.right, disjoint_union_left.mpr ⟨c.dis.mono_right hr, z.dis⟩,
      mem_union_right _ z.fst, z.snd, z.link⟩
  have small := h.key_lt z.right c.right
    (show R ⊂ B from ⟨hr, fun hbr => disjoint_left.mp z.dis z.fst (hbr (hl z.fst))⟩)
  have legal : Legal p (A ∪ B) (A ∪ L) R := by
    simpa only [union_assoc, he] using whole.legal
  have big := card_le_of_key ((le_max_iff.mp (best.2 _ _ legal)).resolve_right small.not_ge)
  rw [← he, h.product z, h.product alt] at big
  have cmp : p.card Y * d.edge {x, y} ≤ p.card A * d.edge {u, v} := by
    have hrle := h.mono g.right z.right hyr
    refine (mul_le_mul_of_nonneg_right hrle (d.edge_nn _
      (mem_queryEdges.mpr ⟨_, _, z.adj.ne, z.link, rfl⟩))).trans ?_
    apply le_of_mul_le_mul_left _ (h.pos L)
    linarith
  have current : Cut p A X u v :=
    ⟨c.left, g.left, c.dis.mono_right (hxl.trans hl), c.fst, hv, c.link⟩
  rw [h.product g, h.product current]
  linarith [mul_le_mul_of_nonneg_left cmp (h.pos X).le]

/-- The selected edge eventually disappears at a charge ≥ P({u,v}) ≥ ab/c. -/
theorem Expanding.pair_product (h : Expanding d) (c : Cut p A B u v) :
    p.card A * p.card B ≤ p.card {u,v} * p.card (A ∪ B) := by
  have hu := h.expand v u c.adj.symm
  have hv := h.expand u v c.adj
  unfold Factors.q at hu hv
  rw [pair_comm v u] at hv
  have hh := one_le_mul_of_one_le_of_one_le hu hv
  have he : p.card {u,v} = d.base u * d.base v * d.edge {u,v} := by
    simpa only [Finset.singleton_union, h.singleton] using h.product c.pair
  rw [h.product c, he]
  linarith [le_mul_of_one_le_right (mul_pos (h.pos A) (h.pos B)).le hh]

end JoinOrder.TreeApprox

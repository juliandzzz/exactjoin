import JoinOrderNext.StartupDual.Agenda
import JoinOrderNext.TreeCuts

/-! # Directed anchor prices for the singleton-peel envelope

Index each side by *remaining* size (equivalently, the exact number removed).
A row combines two nonempty anchor minima on opposite sides of the same
edge. The residual support need not have been chosen by earlier rows. -/

namespace JoinOrder.StartupDual

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {L R X Y S : Finset V} {u v : V} {d : Factors p} {k s : ℕ} {t : JoinTree V}

/-- One complete exit chart per target class. -/
structure Charts (p : Problem V) where
  boundary : ℕ → ℚ
  settled : ℕ → Finset V → ℕ → Prop
  complete : ∀ i, 1 ≤ i → i ≤ 3 → CompleteBoundary p i (boundary i) (settled i)

/-- Inclusive startup price for a feasible nonsingleton label. Infeasible sizes
are excluded from the junction and terminal minima below. -/
def Charts.score (c : Charts p) (i n : ℕ) (x : ℚ) : ℚ :=
  if pairCapacity (c.settled i) i < n then x + c.boundary i
  else if maxSize (c.settled i) i < n then max x (c.boundary i) else x

theorem feasible (ht : On p S t) : 2 * hSat t ≤ S.card := by
  induction t generalizing S with
  | leaf a => simp
  | join l r ihl ihr =>
    obtain ⟨hl, hr, hc⟩ := joinChildren ht
    obtain ⟨he, hpl, hpr⟩ := legalCard hc
    rw [hSat_join, merge]
    have := ihl hl
    have := ihr hr
    omega

theorem positive_class (ht : On p S t) (hn : 2 ≤ S.card) : 1 ≤ hSat t := by
  by_contra! h
  obtain ⟨a, rfl⟩ := (hSat_eq_zero_iff t).mp (by omega)
  simp [← ht.1] at hn

theorem Charts.score_le (c : Charts p) (hp : ∀ T, 0 ≤ p.card T)
    (ht : On p S t) (hk : hSat t = k) (hn : 2 ≤ S.card) {x : ℚ} (hx : x ≤ p.card S) :
    c.score k S.card x ≤ COut p t := by
  subst k
  have chart := c.complete _ (positive_class ht hn) (min_le_left _ _)
  have root : p.card S ≤ COut p t := by
    cases t with
    | leaf a => simp [← ht.1] at hn
    | join l r =>
      rw [COut_join, (joinChildren ht).2.2.1]
      linarith [costNonneg p hp l, costNonneg p hp r]
  unfold score
  split
  · rename_i h
    exact (add_le_add hx le_rfl).trans (startup_exit_proper hp chart ht rfl h (positive_class ht hn))
  · split
    · exact max_le (hx.trans root) (startup_exit_inclusive hp chart ht rfl ‹_›)
    · exact hx.trans root

/-- Connected masks on a side of a cut that retain its endpoint. -/
def anchored (p : Problem V) (L : Finset V) (u : V) (n : ℕ) : Finset (Finset V) :=
  L.powerset.filter fun T => u ∈ T ∧ T.card = n ∧ ∃ t, On p T t

/-- Empty sets of masks are never consulted in a row. -/
def anchor (p : Problem V) (L : Finset V) (u : V) (n : ℕ) : ℚ :=
  if h : (anchored p L u n).Nonempty then (anchored p L u n).inf' h p.card else 0

theorem anchor_le (hp : ∀ T, 0 ≤ p.card T) (h : X ∈ anchored p L u s) :
    0 ≤ anchor p L u s ∧ anchor p L u s ≤ p.card X := by
  rw [anchor, dite_eq_left (show (anchored p L u s).Nonempty from ⟨_, h⟩)]
  exact ⟨le_inf' _ _ (fun T _ => hp T), inf'_le _ h⟩

structure Row (V : Type*) [Fintype V] where
  left : Finset V
  right : Finset V
  u : V
  v : V
  m : Fin (Fintype.card V + 1)
  n : Fin (Fintype.card V + 1)

instance : Fintype (Row V) :=
  Fintype.ofInjective (fun z : Row V => (z.left, z.right, z.u, z.v, z.m, z.n)) (by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simpa only [Prod.mk.injEq, Row.mk.injEq] using h)

def rows (p : Problem V) (S : Finset V) (s : ℕ) : Finset (Row V) :=
  univ.filter fun z => z.left ∪ z.right = S ∧ Cut p z.left z.right z.u z.v ∧
    z.m.val + z.n.val + s = S.card ∧ (anchored p z.left z.u z.m).Nonempty ∧
    (anchored p z.right z.v z.n).Nonempty

def Row.a (z : Row V) (p : Problem V) : ℚ := anchor p z.left z.u z.m
def Row.b (z : Row V) (p : Problem V) : ℚ := anchor p z.right z.v z.n

/-- Lift the actual residual join to a cut of S. This simultaneously supplies a
row for the root-charge minimum and, at a junction, the operand minimum. -/
theorem row_of_cut (d : Factors p) (hg : (queryGraph p).IsAcyclic) (hz : d.floor = 0)
    (hc : Connected p S) (h : Cut p X Y u v) (hs : X ∪ Y ⊆ S)
    (he : (X ∪ Y).card + s = S.card) :
    ∃ z ∈ rows p S s, z.m.val = X.card ∧ z.n.val = Y.card ∧
      z.a p ≤ p.card X ∧ z.b p ≤ p.card Y ∧
      z.a p * z.b p * d.edge {z.u, z.v} ≤ p.card (X ∪ Y) := by
  obtain ⟨L, R, hLR, c, xl, yr⟩ := h.extend hc hs
  have ha : X ∈ anchored p L u X.card :=
    mem_filter.mpr ⟨mem_powerset.mpr xl, h.fst, rfl, h.left⟩
  have hb : Y ∈ anchored p R v Y.card :=
    mem_filter.mpr ⟨mem_powerset.mpr yr, h.snd, rfl, h.right⟩
  obtain ⟨ha0, ha1⟩ := anchor_le d.card_nn ha
  obtain ⟨hb0, hb1⟩ := anchor_le d.card_nn hb
  let z : Row V := ⟨L, R, u, v, ⟨_, Nat.lt_succ_of_le (card_le_univ X)⟩,
    ⟨_, Nat.lt_succ_of_le (card_le_univ Y)⟩⟩
  rw [card_union_of_disjoint h.dis] at he
  refine ⟨z, mem_filter.mpr ⟨mem_univ _, hLR, c, he, ⟨_, ha⟩, ⟨_, hb⟩⟩, rfl, rfl, ha1, hb1, ?_⟩
  rw [h.product d hz hg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha1 hb1 hb0 (d.card_nn X))
    (d.edge_nn _ (mem_queryEdges.mpr ⟨_, _, h.adj.ne, h.link, rfl⟩))

/-- The minimum residual root charge at depth s. Empty depths are unreachable. -/
def tailPrice (d : Factors p) (S : Finset V) (s : ℕ) : ℚ :=
  if h : (rows p S s).Nonempty then
    (rows p S s).inf' h fun z => z.a p * z.b p * d.edge {z.u, z.v}
  else 0

/-- Feasible nonsingleton labels at the first bushy split. -/
def junctions (p : Problem V) (S : Finset V) (s k : ℕ) : Finset (Row V × ℕ × ℕ) :=
  (rows p S s ×ˢ range 4 ×ˢ range 4).filter fun ⟨z, i, j⟩ =>
    1 ≤ i ∧ 1 ≤ j ∧ 2 * i ≤ z.m.val ∧ 2 * j ≤ z.n.val ∧ merge i j = k

def junctionPrice (c : Charts p) (S : Finset V) (s k : ℕ) : WithTop ℚ :=
  (junctions p S s k).inf fun ⟨z, i, j⟩ =>
    ↑(c.score i z.m (z.a p) + c.score j z.n (z.b p))

theorem tailPrice_le {z : Row V} (hz : z ∈ rows p S s) :
    tailPrice d S s ≤ z.a p * z.b p * d.edge {z.u, z.v} := by
  rw [tailPrice, dite_eq_left (show (rows p S s).Nonempty from ⟨_, hz⟩)]
  exact inf'_le _ hz

theorem junctionPrice_le (c : Charts p) (hp : ∀ T, 0 ≤ p.card T)
    {z : Row V} (hz : z ∈ rows p S s) (hm : z.m.val = X.card) (hn : z.n.val = Y.card)
    (ha : z.a p ≤ p.card X) (hb : z.b p ≤ p.card Y)
    {l r : JoinTree V} (hl : On p X l) (hr : On p Y r) (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
    (hk : hSat (.join l r) = k) : junctionPrice c S s k ≤ ↑(COut p l + COut p r) := by
  have hmem : (z, hSat l, hSat r) ∈ junctions p S s k := by
    rw [hSat_join] at hk
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz, mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),
        mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))⟩⟩, positive_class hl hx,
      positive_class hr hy, hm.symm ▸ feasible hl, hn.symm ▸ feasible hr, hk⟩
  unfold junctionPrice
  refine (inf_le hmem).trans ?_
  apply WithTop.coe_mono
  rw [hm, hn]
  exact add_le_add (c.score_le hp hl rfl hx ha) (c.score_le hp hr rfl hy hb)

end

end JoinOrder.StartupDual

import JoinOrder.QueryGraph
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-completeness and W[1]-hardness reduction on floor-free factorized trees

Mechanizes the exact rational hub-and-selector tree reduction from
`k`-Multiple-Choice Sum (`k-MC-SUM`) to exact cross-product-free bushy join
ordering on floor-free multiplicative trees with positive integer base
cardinalities `b_v ≥ 1` and rational selectivities `0 < f_e ≤ 1`
(Theorem 3.1 of the paper).

Notably, the quadratic potential well is proved purely over `ℚ` via the
elementary identity
`q(x) * q(y) - q(x + y) = -x * y * (2 * (x + y) - x * y) / 4`
for `q(u) = 1 - u + u^2 / 2`, avoiding transcendental `exp` altogether.
-/

open scoped BigOperators
open SimpleGraph JoinOrder.QueryGraph

namespace JoinOrder.Hardness

/-! ## 1. Pure-rational exponential-product quadratic well -/

/-- Degree-2 Taylor polynomial `1 - u + u^2 / 2` approximating `exp(-u)` over `ℚ`. -/
def quadPoly (u : Rat) : Rat := 1 - u + u ^ 2 / 2

theorem quadPoly_bounds {u : Rat} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1 : Rat) / 2 ≤ quadPoly u ∧ quadPoly u ≤ 1 := by
  unfold quadPoly
  constructor <;> nlinarith

theorem quadPoly_pos {u : Rat} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 < quadPoly u := by
  linarith [(quadPoly_bounds h0 h1).1]

theorem quadPoly_mul_bounds {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    quadPoly (x + y) - x * y * (x + y) / 2 ≤ quadPoly x * quadPoly y ∧
      quadPoly x * quadPoly y ≤ quadPoly (x + y) := by
  have hdiff : quadPoly x * quadPoly y - quadPoly (x + y) =
      - (x * y * (x + y) / 2) + x ^ 2 * y ^ 2 / 4 := by
    unfold quadPoly; ring
  have hxy_nonneg : 0 ≤ x * y := mul_nonneg hx hy
  have hxy_le : x * y ≤ x + y := by nlinarith
  have hsq : x ^ 2 * y ^ 2 ≤ x * y * (x + y) := by
    have : x ^ 2 * y ^ 2 = (x * y) * (x * y) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hxy_le hxy_nonneg
  constructor
  · have : 0 ≤ x ^ 2 * y ^ 2 / 4 := by positivity
    linarith
  · have : 0 ≤ x * y * (x + y) := by positivity
    linarith

/-- Pure-rational product bound: for nonnegative `us` with sum `S ≤ 1`,
    `q(S) - S^3 / 6 ≤ ∏ q(u) ≤ q(S)`. -/
theorem list_prod_quadPoly_bounds (us : List Rat)
    (hnn : ∀ u ∈ us, 0 ≤ u) (hsum : us.sum ≤ 1) :
    quadPoly us.sum - us.sum ^ 3 / 6 ≤ (us.map quadPoly).prod ∧
      (us.map quadPoly).prod ≤ quadPoly us.sum := by
  induction us with
  | nil =>
      simp [quadPoly]
  | cons x xs ih =>
      have hx0 : 0 ≤ x := hnn x (by simp)
      have hxs_nn : ∀ u ∈ xs, 0 ≤ u := fun u hu => hnn u (by simp [hu])
      have hxs0 : 0 ≤ xs.sum := List.sum_nonneg hxs_nn
      have hsum' : x + xs.sum ≤ 1 := by simpa using hsum
      have hxs1 : xs.sum ≤ 1 := by linarith
      have hx1 : x ≤ 1 := by linarith
      obtain ⟨ihL, ihU⟩ := ih hxs_nn hxs1
      obtain ⟨hqxL, hqxU⟩ := quadPoly_bounds hx0 hx1
      obtain ⟨hmL, hmU⟩ := quadPoly_mul_bounds hx0 hxs0 hsum'
      have hqx_pos : 0 ≤ quadPoly x := by linarith
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      constructor
      · have h1 : quadPoly x * (quadPoly xs.sum - xs.sum ^ 3 / 6) ≤
            quadPoly x * (xs.map quadPoly).prod :=
          mul_le_mul_of_nonneg_left ihL hqx_pos
        have h2 : quadPoly x * (xs.map quadPoly).prod ≥
            quadPoly x * quadPoly xs.sum - quadPoly x * (xs.sum ^ 3 / 6) := by
          linarith
        have h3 : quadPoly x * (xs.sum ^ 3 / 6) ≤ xs.sum ^ 3 / 6 := by
          have hcube : 0 ≤ xs.sum ^ 3 / 6 := by positivity
          nlinarith
        have h4 : 0 ≤ x ^ 3 := by positivity
        have hcube_id : (x + xs.sum) ^ 3 / 6 =
            x ^ 3 / 6 + x * xs.sum * (x + xs.sum) / 2 + xs.sum ^ 3 / 6 := by ring
        linarith
      · have h1 : quadPoly x * (xs.map quadPoly).prod ≤ quadPoly x * quadPoly xs.sum :=
          mul_le_mul_of_nonneg_left ihU hqx_pos
        linarith

/-- Exact algebraic completion of the square: `ε(1 - εT) A + q(εA) = 1 - ε^2 T^2 / 2 + ε^2 (A - T)^2 / 2`. -/
theorem quadratic_well_identity (ε T A : Rat) :
    ε * (1 - ε * T) * A + quadPoly (ε * A) =
      1 - ε ^ 2 * T ^ 2 / 2 + ε ^ 2 * (A - T) ^ 2 / 2 := by
  unfold quadPoly; ring

/-- Combined pure-rational quadratic well bounds for `α A + P`. -/
theorem quadratic_well_bounds {ε T : Rat} (hε : 0 ≤ ε)
    (ds : List Nat) (hsum : ε * (ds.sum : Rat) ≤ 1) :
    let A : Rat := (ds.sum : Rat)
    let P : Rat := (ds.map (fun d : Nat => quadPoly (ε * (d : Rat)))).prod
    1 - ε ^ 2 * T ^ 2 / 2 + ε ^ 2 * (A - T) ^ 2 / 2 - (ε * A) ^ 3 / 6 ≤
      ε * (1 - ε * T) * A + P ∧
    ε * (1 - ε * T) * A + P ≤
      1 - ε ^ 2 * T ^ 2 / 2 + ε ^ 2 * (A - T) ^ 2 / 2 := by
  dsimp only
  let us : List Rat := ds.map (fun d : Nat => ε * (d : Rat))
  have hus_sum : us.sum = ε * (ds.sum : Rat) := by
    have haux : ∀ l : List Nat, (l.map (fun d : Nat => ε * (d : Rat))).sum = ε * (l.sum : Rat) := by
      intro l
      induction l with
      | nil => simp
      | cons d rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
          ring
    exact haux ds
  have hus_nn : ∀ u ∈ us, 0 ≤ u := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨d, _, rfl⟩
    positivity
  have hprod_eq : (us.map quadPoly).prod =
      (ds.map (fun d : Nat => quadPoly (ε * (d : Rat)))).prod := by
    simp [us, List.map_map, Function.comp_def]
  obtain ⟨hL, hU⟩ := list_prod_quadPoly_bounds us hus_nn (hus_sum ▸ hsum)
  rw [hprod_eq, hus_sum] at hL hU
  have hid := quadratic_well_identity ε T (ds.sum : Rat)
  constructor <;> linarith

/-! ## 2. Normalized `k-MC-SUM` instances and hub-and-selector tree -/

/-- A normalized `k-Multiple-Choice Sum` instance represented by positive
    consecutive list differences `gaps i` (corresponding to `0 ∈ L_i`). -/
structure MCSumInstance where
  k : Nat
  hk : 1 ≤ k
  gaps : Fin k → List Nat
  hpos : ∀ i, ∀ d ∈ gaps i, 1 ≤ d
  target : Nat
  hW : 1 ≤ ∑ i : Fin k, (gaps i).sum
  hT : target ≤ ∑ i : Fin k, (gaps i).sum

namespace MCSumInstance

/-- Total span `W = ∑_i max L_i = ∑_i (gaps i).sum`. -/
def W (inst : MCSumInstance) : Nat := ∑ i : Fin inst.k, (inst.gaps i).sum

/-- Total number of vertices in the hub-and-selector tree gadget. -/
def numVerts (inst : MCSumInstance) : Nat :=
  2 * (inst.k + 1) + 2 + 2 * ∑ i : Fin inst.k, (inst.gaps i).length

/-- Value selected from list `i` by choosing `p` complete difference blocks. -/
def choiceVal (inst : MCSumInstance) (i : Fin inst.k) (p : Nat) : Nat :=
  ((inst.gaps i).take p).sum

/-- YES predicate for `k-MC-SUM`. -/
def HasSolution (inst : MCSumInstance) : Prop :=
  ∃ choice : Fin inst.k → Nat,
    (∀ i, choice i ≤ (inst.gaps i).length) ∧
    (∑ i : Fin inst.k, inst.choiceVal i (choice i)) = inst.target

end MCSumInstance

/-- Vertices of the hub-and-selector tree gadget for `inst`. -/
inductive GadgetRel (inst : MCSumInstance) : Type where
  | hub : GadgetRel inst
  | hubSeed : GadgetRel inst
  | gate1 : GadgetRel inst
  | gate2 : GadgetRel inst
  | sel (i : Fin inst.k) : GadgetRel inst
  | selSeed (i : Fin inst.k) : GadgetRel inst
  | blkA (i : Fin inst.k) (j : Fin (inst.gaps i).length) : GadgetRel inst
  | blkB (i : Fin inst.k) (j : Fin (inst.gaps i).length) : GadgetRel inst
  deriving DecidableEq

/-- Explicit equivalence establishing `Fintype (GadgetRel inst)`. -/
def gadgetRelEquiv (inst : MCSumInstance) :
    GadgetRel inst ≃
      (Fin 4 ⊕ (Fin inst.k ⊕ Fin inst.k) ⊕
        ((i : Fin inst.k) × Fin (inst.gaps i).length) ⊕
        ((i : Fin inst.k) × Fin (inst.gaps i).length)) where
  toFun
    | .hub => Sum.inl 0
    | .hubSeed => Sum.inl 1
    | .gate1 => Sum.inl 2
    | .gate2 => Sum.inl 3
    | .sel i => Sum.inr (Sum.inl (Sum.inl i))
    | .selSeed i => Sum.inr (Sum.inl (Sum.inr i))
    | .blkA i j => Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩))
    | .blkB i j => Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩))
  invFun
    | Sum.inl ⟨0, _⟩ => .hub
    | Sum.inl ⟨1, _⟩ => .hubSeed
    | Sum.inl ⟨2, _⟩ => .gate1
    | Sum.inl ⟨3, _⟩ => .gate2
    | Sum.inr (Sum.inl (Sum.inl i)) => .sel i
    | Sum.inr (Sum.inl (Sum.inr i)) => .selSeed i
    | Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩)) => .blkA i j
    | Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩)) => .blkB i j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | (i | i) | ⟨i, j⟩ | ⟨i, j⟩
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance (inst : MCSumInstance) : Fintype (GadgetRel inst) :=
  Fintype.ofEquiv _ (gadgetRelEquiv inst).symm

instance (inst : MCSumInstance) : Nonempty (GadgetRel inst) := ⟨.hub⟩

theorem card_gadgetRel (inst : MCSumInstance) :
    Fintype.card (GadgetRel inst) = inst.numVerts := by
  rw [Fintype.card_congr (gadgetRelEquiv inst)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, MCSumInstance.numVerts]
  omega

/-- Unique parent in the hub-rooted gadget tree (`none` iff `v = hub`). -/
def parent {inst : MCSumInstance} : GadgetRel inst → Option (GadgetRel inst)
  | .hub => none
  | .hubSeed => some .hub
  | .gate1 => some .hub
  | .gate2 => some .gate1
  | .sel _ => some .hub
  | .selSeed i => some (.sel i)
  | .blkA i ⟨0, _⟩ => some (.sel i)
  | .blkA i ⟨j + 1, hj⟩ => some (.blkB i ⟨j, by omega⟩)
  | .blkB i j => some (.blkA i j)

/-- Depth from `hub` in the gadget tree. -/
def depth {inst : MCSumInstance} : GadgetRel inst → Nat
  | .hub => 0
  | .hubSeed => 1
  | .gate1 => 1
  | .gate2 => 2
  | .sel _ => 1
  | .selSeed _ => 2
  | .blkA _ j => 2 * j.1 + 2
  | .blkB _ j => 2 * j.1 + 3

theorem parent_eq_none_iff {inst : MCSumInstance} (v : GadgetRel inst) :
    parent v = none ↔ v = .hub := by
  cases v with
  | blkA i j => rcases j with ⟨_ | j, hj⟩ <;> simp [parent]
  | _ => simp [parent]

theorem depth_parent_lt {inst : MCSumInstance} {v p : GadgetRel inst}
    (hp : parent v = some p) : depth p < depth v := by
  cases v with
  | hub => simp [parent] at hp
  | hubSeed => simp [parent] at hp; subst hp; simp [depth]
  | gate1 => simp [parent] at hp; subst hp; simp [depth]
  | gate2 => simp [parent] at hp; subst hp; simp [depth]
  | sel i => simp [parent] at hp; subst hp; simp [depth]
  | selSeed i => simp [parent] at hp; subst hp; simp [depth]
  | blkA i j =>
      rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hp <;> subst hp <;> (simp [depth]; try omega)
  | blkB i j => simp [parent] at hp; subst hp; simp [depth]

/-- Directed parent-child adjacency for the gadget tree. -/
def gadgetAdj {inst : MCSumInstance} (u v : GadgetRel inst) : Prop :=
  parent v = some u

instance {inst : MCSumInstance} : DecidableRel (@gadgetAdj inst) := by
  intro u v; unfold gadgetAdj; infer_instance

/-- Every vertex has a path to `hub` in any `Problem` with adjacency `gadgetAdj`. -/
theorem reachable_hub {inst : MCSumInstance} (card : Finset (GadgetRel inst) → Rat) :
    ∀ v : GadgetRel inst,
      (queryGraph (Problem.mk (@gadgetAdj inst) card)).Reachable v .hub := by
  intro v
  have haux : ∀ d (w : GadgetRel inst), depth w = d →
      (queryGraph (Problem.mk (@gadgetAdj inst) card)).Reachable w .hub := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro w hdw
        cases hp : parent w with
        | none =>
            have hw : w = .hub := (parent_eq_none_iff w).mp hp
            subst hw; exact Reachable.refl _
        | some p =>
            have hlt : depth p < d := hdw ▸ depth_parent_lt hp
            have hwp : (queryGraph (Problem.mk (@gadgetAdj inst) card)).Adj w p := by
              refine ⟨?_, Or.inr hp⟩
              intro heq; subst heq; exact Nat.lt_irrefl _ (depth_parent_lt hp)
            exact (SimpleGraph.Adj.reachable hwp).trans (ih (depth p) hlt p rfl)
  exact haux (depth v) v rfl

/-- The edge inventory `{ {v, parent v} | v ≠ hub }` has cardinality `|V| - 1`. -/
def gadgetEdgeInventory (inst : MCSumInstance) : Finset (Finset (GadgetRel inst)) :=
  (Finset.univ.erase .hub).image fun v =>
    match parent v with
    | some p => {v, p}
    | none => {v}

theorem gadgetEdgeInventory_mem_of_parent {inst : MCSumInstance} {v p : GadgetRel inst}
    (hp : parent v = some p) : ({v, p} : Finset (GadgetRel inst)) ∈ gadgetEdgeInventory inst := by
  have hne : v ≠ .hub := by intro h; subst h; simp [parent] at hp
  refine Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
  simp [hp]

theorem gadget_treeInventory (inst : MCSumInstance) (card : Finset (GadgetRel inst) → Rat) :
    TreeInventory (Problem.mk (@gadgetAdj inst) card) (gadgetEdgeInventory inst) where
  edgeSize e he := by
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hne : v ≠ .hub := (Finset.mem_erase.mp hv).1
    cases hp : parent v with
    | none => exact absurd ((parent_eq_none_iff v).mp hp) hne
    | some p =>
        have hvp : v ≠ p := by intro h; subst h; exact Nat.lt_irrefl _ (depth_parent_lt hp)
        simp [hvp]
  coversAdj {x y} hxy hadj := by
    rcases hadj with h1 | h2
    · have := gadgetEdgeInventory_mem_of_parent h1
      rwa [Finset.pair_comm] at this
    · exact gadgetEdgeInventory_mem_of_parent h2
  edgeCount := by
    have hinj : Set.InjOn
        (fun v : GadgetRel inst => match parent v with | some p => ({v, p} : Finset _) | none => {v})
        (Finset.univ.erase (GadgetRel.hub (inst := inst)) : Set (GadgetRel inst)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hne1 : v₁ ≠ .hub := (Finset.mem_erase.mp hv₁).1
      have hne2 : v₂ ≠ .hub := (Finset.mem_erase.mp hv₂).1
      cases hp1 : parent v₁ with
      | none => exact absurd ((parent_eq_none_iff v₁).mp hp1) hne1
      | some p₁ =>
          cases hp2 : parent v₂ with
          | none => exact absurd ((parent_eq_none_iff v₂).mp hp2) hne2
          | some p₂ =>
              simp only [hp1, hp2] at heq
              have hd1 : depth p₁ < depth v₁ := depth_parent_lt hp1
              have hd2 : depth p₂ < depth v₂ := depth_parent_lt hp2
              have hv1_in : v₁ ∈ ({v₂, p₂} : Finset _) := heq ▸ Finset.mem_insert_self v₁ {p₁}
              have hv2_in : v₂ ∈ ({v₁, p₁} : Finset _) := heq.symm ▸ Finset.mem_insert_self v₂ {p₂}
              rcases Finset.mem_insert.mp hv1_in with h | h
              · exact h
              · have hp2_eq : v₁ = p₂ := Finset.mem_singleton.mp h
                rcases Finset.mem_insert.mp hv2_in with h' | h'
                · exact h'.symm
                · have hp1_eq : v₂ = p₁ := Finset.mem_singleton.mp h'
                  subst hp1_eq; subst hp2_eq; omega
    rw [gadgetEdgeInventory, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ GadgetRel.hub), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card (GadgetRel inst) := by
      rw [card_gadgetRel]; unfold MCSumInstance.numVerts; omega
    omega

/-- The query graph of the hub-and-selector gadget is a tree. -/
theorem gadget_isTree (inst : MCSumInstance) (card : Finset (GadgetRel inst) → Rat) :
    (queryGraph (Problem.mk (@gadgetAdj inst) card)).IsTree := by
  let G := queryGraph (Problem.mk (@gadgetAdj inst) card)
  have hconn : G.Connected := by
    refine ⟨fun u v => (reachable_hub card u).trans (reachable_hub card v).symm⟩
  -- Acyclicity via unique parent with strictly decreasing depth:
  -- any cycle has a vertex of maximum depth, whose two distinct neighbors in the cycle
  -- would both have to be its unique parent.
  refine ⟨hconn, ?_⟩
  intro v p hp
  -- Use Mathlib's `isTree_iff_connected_and_card` via edge count |E| + 1 = |V|.
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (GadgetRel inst) := by
    classical
    have hfin : G.edgeFinset.card + 1 = Fintype.card (GadgetRel inst) := by
      have hsub : G.edgeFinset.card ≤ (gadgetEdgeInventory inst).card := by
        let φ : Sym2 (GadgetRel inst) → Finset (GadgetRel inst) :=
          Sym2.lift ⟨fun a b => {a, b}, fun a b => Finset.pair_comm a b⟩
        have hinj : Set.InjOn φ (G.edgeFinset : Set (Sym2 (GadgetRel inst))) := by
          intro e₁ he₁ e₂ he₂ hEq
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d =>
              change ({a, b} : Finset _) = {c, d} at hEq
              have ha : a ∈ ({c, d} : Finset _) := hEq ▸ Finset.mem_insert_self a {b}
              have hb : b ∈ ({c, d} : Finset _) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              have hc : c ∈ ({a, b} : Finset _) := hEq.symm ▸ Finset.mem_insert_self c {d}
              have hd : d ∈ ({a, b} : Finset _) := hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · rcases Finset.mem_insert.mp hb with rfl | hb'
                · rcases Finset.mem_insert.mp hd with rfl | hd'
                  · rfl
                  · rw [Finset.mem_singleton.mp hd']
                · rw [Finset.mem_singleton.mp hb']
              · have hac : a = d := Finset.mem_singleton.mp ha'
                subst hac
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Sym2.eq_swap
                · have hbd : b = a := Finset.mem_singleton.mp hb'
                  have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₁
                  exact absurd hbd.symm hab.ne
        have himg : G.edgeFinset.image φ ⊆ gadgetEdgeInventory inst := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            exact (gadget_treeInventory inst card).coversAdj hab.ne hab.2
        calc G.edgeFinset.card
            = (G.edgeFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (gadgetEdgeInventory inst).card := Finset.card_le_card himg
      have hge := hconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hge
      have hinv := (gadget_treeInventory inst card).edgeCount
      have hge' : Fintype.card (GadgetRel inst) ≤ G.edgeFinset.card + 1 := by
        simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using hge
      omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using hfin
  exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic p hp

/-! ## 3. Tree-connected supports (`TreeSubtreeAt`) and exact factorized cardinalities -/

/-- `S` is a connected subtree of the hub-rooted gadget tree with unique shallowest vertex `r`. -/
def TreeSubtreeAt {inst : MCSumInstance} (S : Finset (GadgetRel inst)) (r : GadgetRel inst) : Prop :=
  r ∈ S ∧
  (match parent r with | some p => p ∉ S | none => True) ∧
  ∀ v ∈ S, v ≠ r → match parent v with | some p => p ∈ S | none => False

theorem depth_le_of_treeSubtreeAt {inst : MCSumInstance}
    {S : Finset (GadgetRel inst)} {r : GadgetRel inst} (hS : TreeSubtreeAt S r) :
    ∀ v ∈ S, depth r ≤ depth v := by
  have haux : ∀ d (v : GadgetRel inst), depth v = d → v ∈ S → depth r ≤ depth v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro v hdv hvS
        by_cases hvr : v = r
        · subst hvr; exact le_rfl
        · have hp := hS.2.2 v hvS hvr
          cases hpar : parent v with
          | none => simp [hpar] at hp
          | some p =>
              simp only [hpar] at hp
              have hlt : depth p < depth v := depth_parent_lt hpar
              have hle := ih (depth p) (hdv ▸ hlt) p rfl hp
              omega
  intro v hv
  exact haux (depth v) v rfl hv

theorem treeSubtreeAt_root_eq_of_hub_mem {inst : MCSumInstance}
    {S : Finset (GadgetRel inst)} {r : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hhub : .hub ∈ S) : r = .hub := by
  have hle := depth_le_of_treeSubtreeAt hS .hub hhub
  simp only [depth, Nat.le_zero] at hle
  cases r with
  | hub => rfl
  | blkA _ j => simp [depth] at hle
  | blkB _ j => simp [depth] at hle
  | _ => simp [depth] at hle

theorem treeSubtreeAt_parent_mem {inst : MCSumInstance}
    {S : Finset (GadgetRel inst)} {r v p : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hv : v ∈ S) (hne : v ≠ r) (hp : parent v = some p) : p ∈ S := by
  have h := hS.2.2 v hv hne
  simpa [hp] using h

theorem treeSubtreeAt_root_of_parent_notMem {inst : MCSumInstance}
    {S : Finset (GadgetRel inst)} {r v p : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hv : v ∈ S) (hp : parent v = some p) (hpNot : p ∉ S) : v = r := by
  by_contra hne
  exact hpNot (treeSubtreeAt_parent_mem hS hv hne hp)

theorem treeSubtreeAt_union {inst : MCSumInstance}
    {L R : Finset (GadgetRel inst)} {rL rR : GadgetRel inst}
    (hL : TreeSubtreeAt L rL) (hR : TreeSubtreeAt R rR) (hdisj : Disjoint L R)
    (hcross : ∃ x ∈ L, ∃ y ∈ R, parent y = some x ∨ parent x = some y) :
    TreeSubtreeAt (L ∪ R) rL ∨ TreeSubtreeAt (L ∪ R) rR := by
  obtain ⟨x, hxL, y, hyR, hadj⟩ := hcross
  rcases hadj with hyx | hxy
  · -- `parent y = some x` with `x ∈ L`, so `x ∉ R`, forcing `y = rR` and combined root `rL`.
    have hxNotR : x ∉ R := Finset.disjoint_left.mp hdisj hxL
    have hy_eq : y = rR := treeSubtreeAt_root_of_parent_notMem hR hyR hyx hxNotR
    subst y
    have hdepth_rL_lt : depth rL < depth rR := by
      have h1 := depth_le_of_treeSubtreeAt hL x hxL
      have h2 := depth_parent_lt hyx
      omega
    left
    refine ⟨Finset.mem_union_left R hL.1, ?_, ?_⟩
    · cases hprL : parent rL with
      | none => trivial
      | some p =>
          intro hpU
          rcases Finset.mem_union.mp hpU with hpL | hpR
          · have hnotL := hL.2.1; simp [hprL] at hnotL; exact hnotL hpL
          · have h1 := depth_le_of_treeSubtreeAt hR p hpR
            have h2 := depth_parent_lt hprL
            omega
    · intro v hvU hne
      rcases Finset.mem_union.mp hvU with hvL | hvR
      · have h := hL.2.2 v hvL hne
        cases hpv : parent v with
        | none => simp [hpv] at h
        | some p => simp [hpv] at h ⊢; exact Or.inl h
      · by_cases hvr : v = rR
        · subst hvr; simp [hyx, hxL]
        · have h := hR.2.2 v hvR hvr
          cases hpv : parent v with
          | none => simp [hpv] at h
          | some p => simp [hpv] at h ⊢; exact Or.inr h
  · -- Symmetric case `parent x = some y`: `x = rL` and combined root `rR`.
    have hyNotL : y ∉ L := Finset.disjoint_right.mp hdisj hyR
    have hx_eq : x = rL := treeSubtreeAt_root_of_parent_notMem hL hxL hxy hyNotL
    subst x
    have hdepth_rR_lt : depth rR < depth rL := by
      have h1 := depth_le_of_treeSubtreeAt hR y hyR
      have h2 := depth_parent_lt hxy
      omega
    right
    refine ⟨Finset.mem_union_right L hR.1, ?_, ?_⟩
    · cases hprR : parent rR with
      | none => trivial
      | some p =>
          intro hpU
          rcases Finset.mem_union.mp hpU with hpL | hpR
          · have h1 := depth_le_of_treeSubtreeAt hL p hpL
            have h2 := depth_parent_lt hprR
            omega
          · have hnotR := hR.2.1; simp [hprR] at hnotR; exact hnotR hpR
    · intro v hvU hne
      rcases Finset.mem_union.mp hvU with hvL | hvR
      · by_cases hvr : v = rL
        · subst hvr; simp [hxy, hyR]
        · have h := hL.2.2 v hvL hvr
          cases hpv : parent v with
          | none => simp [hpv] at h
          | some p => simp [hpv] at h ⊢; exact Or.inl h
      · have h := hR.2.2 v hvR hne
        cases hpv : parent v with
        | none => simp [hpv] at h
        | some p => simp [hpv] at h ⊢; exact Or.inr h

/-- Every duplicate-free cross-product-free subtree on `gadgetAdj` induces a rooted tree support. -/
theorem exists_treeSubtreeAt_of_valid {inst : MCSumInstance}
    (card : Finset (GadgetRel inst) → Rat) (t : JoinTree (GadgetRel inst))
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (Problem.mk (@gadgetAdj inst) card) t) :
    ∃ r, TreeSubtreeAt t.leafSet r := by
  induction t with
  | leaf v =>
      refine ⟨v, by simp, ?_, ?_⟩
      · cases hp : parent v with
        | none => trivial
        | some p =>
            simp only [JoinTree.leafSet_leaf, Finset.mem_singleton]
            intro heq; subst heq; exact Nat.lt_irrefl _ (depth_parent_lt hp)
      · intro w hw hne
        simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hw
        exact absurd hw hne
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      obtain ⟨hcross, hcl, hcr⟩ := hc
      obtain ⟨rL, hrL⟩ := ihl hnl hcl
      obtain ⟨rR, hrR⟩ := ihr hnr hcr
      have hdisj := children_leafSets_disjoint l r hn
      have hcross' : ∃ x ∈ l.leafSet, ∃ y ∈ r.leafSet, parent y = some x ∨ parent x = some y := by
        obtain ⟨x, hx, y, hy, hadj⟩ := hcross
        exact ⟨x, hx, y, hy, hadj⟩
      rcases treeSubtreeAt_union hrL hrR hdisj hcross' with h1 | h2
      · exact ⟨rL, by simpa using h1⟩
      · exact ⟨rR, by simpa using h2⟩

/-- Boolean indicator that `v`'s parent exists and belongs to `S`. -/
def parentIn {inst : MCSumInstance} (S : Finset (GadgetRel inst)) (v : GadgetRel inst) : Bool :=
  match parent v with
  | some p => decide (p ∈ S)
  | none => false

/-- Exact floor-free factorized cardinality on the hub-rooted tree:
    `C(S) = (∏_{v ∈ S} b_v) * (∏_{v ∈ S, parent v ∈ S} f_v)`. -/
def factorizedCard {inst : MCSumInstance} (b f : GadgetRel inst → Rat)
    (S : Finset (GadgetRel inst)) : Rat :=
  (∏ v ∈ S, b v) * (∏ v ∈ S.filter (fun v => parentIn S v = true), f v)

theorem filter_parent_eq_erase {inst : MCSumInstance}
    {S : Finset (GadgetRel inst)} {r : GadgetRel inst} (hS : TreeSubtreeAt S r) :
    S.filter (fun v => parentIn S v = true) = S.erase r := by
  ext v
  rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hvS, hpar⟩
    refine ⟨?_, hvS⟩
    intro hvr; subst hvr
    have hnot := hS.2.1
    cases hp : parent v with
    | none => simp [parentIn, hp] at hpar
    | some p => simp [parentIn, hp] at hpar hnot; exact hnot hpar
  · rintro ⟨hne, hvS⟩
    refine ⟨hvS, ?_⟩
    have h := hS.2.2 v hvS hne
    cases hp : parent v with
    | none => simp [hp] at h
    | some p => simp [parentIn, hp] at h ⊢; exact h

/-- On any tree-connected support `S` rooted at `r`,
    `factorizedCard b f S = b r * ∏_{v ∈ S.erase r} (b v * f v)`. -/
theorem factorizedCard_eq_root_mul_prod {inst : MCSumInstance}
    (b f : GadgetRel inst → Rat) {S : Finset (GadgetRel inst)} {r : GadgetRel inst}
    (hS : TreeSubtreeAt S r) :
    factorizedCard b f S = b r * ∏ v ∈ S.erase r, (b v * f v) := by
  unfold factorizedCard
  rw [filter_parent_eq_erase hS, ← Finset.mul_prod_erase S b hS.1, Finset.prod_mul_distrib]
  ring

/-- Uniform scaling `b' = L * b`, `f' = f / L` multiplies `factorizedCard` by `L` on every tree-connected support. -/
theorem factorizedCard_scale {inst : MCSumInstance}
    (b f : GadgetRel inst → Rat) {L : Rat} (hL : L ≠ 0)
    {S : Finset (GadgetRel inst)} {r : GadgetRel inst} (hS : TreeSubtreeAt S r) :
    factorizedCard (fun v => L * b v) (fun v => f v / L) S = L * factorizedCard b f S := by
  rw [factorizedCard_eq_root_mul_prod _ _ hS, factorizedCard_eq_root_mul_prod _ _ hS]
  have hterm : ∀ v ∈ S.erase r, (L * b v) * (f v / L) = b v * f v := by
    intro v _; field_simp [hL]
  rw [Finset.prod_congr rfl hterm]
  ring

/-! ## 4. Exact rational parameters of the hub-and-selector reduction -/

section Parameters

variable (inst : MCSumInstance)

def eps : Rat := 1 / (1000 * ((1 + (inst.W : Rat)) ^ 3))
def alpha : Rat := eps inst * (1 - eps inst * (inst.target : Rat))
def rVal : Rat := 1 / 4
def Q : Rat := 1000 * ((inst.numVerts : Rat) + 1) * (4 : Rat) ^ inst.k / (eps inst) ^ 2
def H : Rat := (4 : Rat) ^ inst.k / Q inst
def xVal : Rat := eps inst / (100 * Q inst)
def gamma : Rat :=
  (eps inst) ^ 2 / (1000 * ((inst.numVerts : Rat) + 1) * (1 + 200 * Q inst * (inst.W : Rat)))
def capU : Rat :=
  1 - (eps inst) ^ 2 * (inst.target : Rat) ^ 2 / 2 + (eps inst) ^ 2 / 4

/-- Complete-block multiplier `t_{i,j} = 1 - ε δ + (ε δ)^2 / 2`. -/
def blkT (i : Fin inst.k) (j : Fin (inst.gaps i).length) : Rat :=
  quadPoly (eps inst * (((inst.gaps i).get j : Nat) : Rat))

/-- Prefix multiplier product `P_{i,p} = ∏_{m < p} t_{i,m}`. -/
def prefixProd (i : Fin inst.k) (p : Nat) : Rat :=
  (((inst.gaps i).take p).map (fun d : Nat => quadPoly (eps inst * (d : Rat)))).prod

/-- Local cost coefficient `c_{i,j} = α δ / (x P_{i,j})`. -/
def blkC (i : Fin inst.k) (j : Fin (inst.gaps i).length) : Rat :=
  alpha inst * (((inst.gaps i).get j : Nat) : Rat) / (xVal inst * prefixProd inst i j.1)

/-- First and second vertex multipliers `(a_{i,j}, b_{i,j})` of difference block `(i, j)`. -/
def blkAVal (i : Fin inst.k) (j : Fin (inst.gaps i).length) : Rat :=
  blkC inst i j - blkT inst i j

def blkBVal (i : Fin inst.k) (j : Fin (inst.gaps i).length) : Rat :=
  blkT inst i j / blkAVal inst i j

theorem W_ge_one : (1 : Rat) ≤ (inst.W : Rat) := by
  exact_mod_cast inst.hW

theorem target_le_W : (inst.target : Rat) ≤ (inst.W : Rat) := by
  exact_mod_cast inst.hT

theorem eps_pos : 0 < eps inst := by
  unfold eps; positivity

theorem eps_mul_W_le : eps inst * (inst.W : Rat) ≤ 1 / 1000 := by
  unfold eps
  have hW : (0 : Rat) ≤ (inst.W : Rat) := Nat.cast_nonneg _
  have h1 : (inst.W : Rat) ≤ (1 + (inst.W : Rat)) ^ 3 := by
    have hexp : (1 + (inst.W : Rat)) ^ 3 =
        1 + 3 * (inst.W : Rat) + 3 * (inst.W : Rat) ^ 2 + (inst.W : Rat) ^ 3 := by ring
    nlinarith [sq_nonneg (inst.W : Rat), pow_nonneg hW 3]
  have hden : (0 : Rat) < 1000 * (1 + (inst.W : Rat)) ^ 3 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num : (0 : Rat) < 1000)]
  nlinarith

theorem eps_cube_W_cube_le : (eps inst * (inst.W : Rat)) ^ 3 ≤ (eps inst) ^ 2 / 1000 := by
  have hW : (0 : Rat) ≤ (inst.W : Rat) := Nat.cast_nonneg _
  have hε := eps_pos inst
  have h1 : (inst.W : Rat) ^ 3 ≤ (1 + (inst.W : Rat)) ^ 3 := by
    have hexp : (1 + (inst.W : Rat)) ^ 3 =
        1 + 3 * (inst.W : Rat) + 3 * (inst.W : Rat) ^ 2 + (inst.W : Rat) ^ 3 := by ring
    nlinarith [sq_nonneg (inst.W : Rat)]
  have h2 : eps inst * (inst.W : Rat) ^ 3 ≤ 1 / 1000 := by
    unfold eps
    have hden : (0 : Rat) < 1000 * (1 + (inst.W : Rat)) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num : (0 : Rat) < 1000)]
    nlinarith
  have hsq : (0 : Rat) ≤ (eps inst) ^ 2 := sq_nonneg _
  calc (eps inst * (inst.W : Rat)) ^ 3
      = (eps inst) ^ 2 * (eps inst * (inst.W : Rat) ^ 3) := by ring
    _ ≤ (eps inst) ^ 2 * (1 / 1000) := mul_le_mul_of_nonneg_left h2 hsq
    _ = (eps inst) ^ 2 / 1000 := by ring

theorem eps_le_one_div_1000 : eps inst ≤ 1 / 1000 := by
  have hW := W_ge_one inst
  have h1 := eps_mul_W_le inst
  have hε := eps_pos inst
  nlinarith

theorem alpha_bounds : eps inst / 2 ≤ alpha inst ∧ alpha inst ≤ eps inst := by
  unfold alpha
  have hε := eps_pos inst
  have hT : (0 : Rat) ≤ (inst.target : Rat) := Nat.cast_nonneg _
  have hTW := target_le_W inst
  have hεT : eps inst * (inst.target : Rat) ≤ 1 / 1000 := by
    calc eps inst * (inst.target : Rat) ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left hTW hε.le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
  constructor
  · nlinarith
  · have hnn : 0 ≤ (eps inst) ^ 2 * (inst.target : Rat) := by positivity
    nlinarith

theorem alpha_pos : 0 < alpha inst := by
  linarith [eps_pos inst, (alpha_bounds inst).1]

theorem Q_pos : 0 < Q inst := by
  unfold Q; have := eps_pos inst; positivity

theorem Q_ge_1000 : (1000 : Rat) ≤ Q inst := by
  unfold Q
  have hε := eps_pos inst
  have hε2 : (eps inst) ^ 2 ≤ 1 := by
    have h1 := eps_le_one_div_1000 inst
    nlinarith
  have h4 : (1 : Rat) ≤ (4 : Rat) ^ inst.k := one_le_pow₀ (by norm_num)
  have hn : (1 : Rat) ≤ (inst.numVerts : Rat) + 1 := by
    have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  nlinarith

theorem H_pos : 0 < H inst := by
  unfold H; have := Q_pos inst; positivity

theorem H_eq : H inst = (eps inst) ^ 2 / (1000 * ((inst.numVerts : Rat) + 1)) := by
  unfold H Q
  have hε : eps inst ≠ 0 := (eps_pos inst).ne'
  have h4 : (4 : Rat) ^ inst.k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn : ((inst.numVerts : Rat) + 1) ≠ 0 := by
    have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _
    linarith
  field_simp

theorem xVal_pos : 0 < xVal inst := by
  unfold xVal; have := eps_pos inst; have := Q_pos inst; positivity

theorem xVal_le_H : xVal inst ≤ H inst := by
  rw [H_eq]
  unfold xVal Q
  have hε := eps_pos inst
  have h4 : (1 : Rat) ≤ (4 : Rat) ^ inst.k := one_le_pow₀ (by norm_num)
  have h4_ne : (4 : Rat) ^ inst.k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn : (0 : Rat) < (inst.numVerts : Rat) + 1 := by
    have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _
    linarith
  have h1 : eps inst / (100 * (1000 * ((inst.numVerts : Rat) + 1) * (4 : Rat) ^ inst.k / (eps inst) ^ 2))
      = (eps inst) ^ 3 / (100000 * ((inst.numVerts : Rat) + 1) * (4 : Rat) ^ inst.k) := by
    field_simp [hε.ne', h4_ne, hn.ne']
    ring
  rw [h1]
  have hε1 : eps inst ≤ 1 := by linarith [eps_le_one_div_1000 inst]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (eps inst) ^ 2 := sq_nonneg _
  have hnum : (eps inst) ^ 3 * (1000 * ((inst.numVerts : Rat) + 1))
      ≤ (eps inst) ^ 2 * (1000 * ((inst.numVerts : Rat) + 1)) := by
    have : (eps inst) ^ 3 ≤ (eps inst) ^ 2 := by nlinarith
    nlinarith
  have hden : (eps inst) ^ 2 * (1000 * ((inst.numVerts : Rat) + 1))
      ≤ (eps inst) ^ 2 * (100000 * ((inst.numVerts : Rat) + 1) * (4 : Rat) ^ inst.k) := by
    have hfact : 1000 * ((inst.numVerts : Rat) + 1) ≤
        100000 * ((inst.numVerts : Rat) + 1) * (4 : Rat) ^ inst.k := by nlinarith
    exact mul_le_mul_of_nonneg_left hfact hsq
  linarith

theorem gamma_pos : 0 < gamma inst := by
  unfold gamma; have := eps_pos inst; have := Q_pos inst; positivity

theorem take_sum_le_W (i : Fin inst.k) (p : Nat) :
    (((inst.gaps i).take p).sum : Rat) ≤ (inst.W : Rat) := by
  have h1 : ((inst.gaps i).take p).sum ≤ (inst.gaps i).sum := by
    have hsplit : (inst.gaps i).take p ++ (inst.gaps i).drop p = inst.gaps i :=
      List.take_append_drop p (inst.gaps i)
    have := congrArg List.sum hsplit
    rw [List.sum_append] at this
    omega
  have h2 : (inst.gaps i).sum ≤ inst.W :=
    Finset.single_le_sum (f := fun j => (inst.gaps j).sum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact_mod_cast le_trans h1 h2

theorem gap_le_W (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    (((inst.gaps i).get j : Nat) : Rat) ≤ (inst.W : Rat) := by
  have hmem : (inst.gaps i).get j ∈ inst.gaps i := List.get_mem _ _
  have h1 : (inst.gaps i).get j ≤ (inst.gaps i).sum := List.le_sum_of_mem hmem
  have h2 : (inst.gaps i).sum ≤ inst.W :=
    Finset.single_le_sum (f := fun m => (inst.gaps m).sum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact_mod_cast le_trans h1 h2

theorem gap_ge_one (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    (1 : Rat) ≤ (((inst.gaps i).get j : Nat) : Rat) := by
  exact_mod_cast inst.hpos i _ (List.get_mem _ _)

theorem prefixProd_bounds (i : Fin inst.k) (p : Nat) :
    (1 : Rat) / 2 < prefixProd inst i p ∧ prefixProd inst i p ≤ 1 := by
  unfold prefixProd
  let ds := (inst.gaps i).take p
  let us : List Rat := ds.map (fun d : Nat => eps inst * (d : Rat))
  have hus_sum : us.sum = eps inst * (ds.sum : Rat) := by
    have haux : ∀ l : List Nat, (l.map (fun d : Nat => eps inst * (d : Rat))).sum =
        eps inst * (l.sum : Rat) := by
      intro l; induction l with
      | nil => simp
      | cons d rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
    exact haux ds
  have hus_nn : ∀ u ∈ us, 0 ≤ u := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, _, rfl⟩
    exact mul_nonneg (eps_pos inst).le (Nat.cast_nonneg _)
  have hsum_le : us.sum ≤ 1 / 1000 := by
    rw [hus_sum]
    calc eps inst * (ds.sum : Rat) ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left (take_sum_le_W inst i p) (eps_pos inst).le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
  obtain ⟨hL, hU⟩ := list_prod_quadPoly_bounds us hus_nn (by linarith)
  have hprod_eq : (us.map quadPoly).prod =
      (ds.map (fun d : Nat => quadPoly (eps inst * (d : Rat)))).prod := by
    simp [us, List.map_map, Function.comp_def]
  rw [hprod_eq] at hL hU
  have hsum0 : 0 ≤ us.sum := List.sum_nonneg hus_nn
  have hqU : quadPoly us.sum ≤ 1 := (quadPoly_bounds hsum0 (by linarith)).2
  have hqL : (1 : Rat) / 2 < quadPoly us.sum - us.sum ^ 3 / 6 := by
    unfold quadPoly; nlinarith
  exact ⟨lt_of_lt_of_le hqL hL, le_trans hU hqU⟩

theorem blkT_bounds (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    (1 : Rat) / 2 ≤ blkT inst i j ∧ blkT inst i j ≤ 1 := by
  unfold blkT
  have h0 : 0 ≤ eps inst * (((inst.gaps i).get j : Nat) : Rat) :=
    mul_nonneg (eps_pos inst).le (Nat.cast_nonneg _)
  have h1 : eps inst * (((inst.gaps i).get j : Nat) : Rat) ≤ 1 := by
    calc eps inst * (((inst.gaps i).get j : Nat) : Rat)
        ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left (gap_le_W inst i j) (eps_pos inst).le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
      _ ≤ 1 := by norm_num
  exact quadPoly_bounds h0 h1

theorem blkC_bounds (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    50 * Q inst ≤ blkC inst i j ∧ blkC inst i j ≤ 200 * Q inst * (inst.W : Rat) := by
  unfold blkC xVal
  have hε := eps_pos inst
  have hQ := Q_pos inst
  have hd1 := gap_ge_one inst i j
  have hdW := gap_le_W inst i j
  obtain ⟨hP_lo, hP_hi⟩ := prefixProd_bounds inst i j.1
  have hP_pos : 0 < prefixProd inst i j.1 := by linarith
  obtain ⟨hα_lo, hα_hi⟩ := alpha_bounds inst
  have hrew : alpha inst * (((inst.gaps i).get j : Nat) : Rat) /
      (eps inst / (100 * Q inst) * prefixProd inst i j.1) =
      (alpha inst / eps inst) * (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat) /
      prefixProd inst i j.1 := by
    field_simp
  rw [hrew]
  constructor
  · rw [le_div_iff₀ hP_pos]
    have h1 : (1 : Rat) / 2 ≤ alpha inst / eps inst := by
      rw [le_div_iff₀ hε]; linarith
    have h2 : 50 * Q inst ≤ (alpha inst / eps inst) * (100 * Q inst) := by nlinarith
    have h3 : 50 * Q inst ≤ (alpha inst / eps inst) * (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat) := by
      nlinarith
    nlinarith
  · rw [div_le_iff₀ hP_pos]
    have h1 : alpha inst / eps inst ≤ 1 := by
      rw [div_le_iff₀ hε]; linarith
    have h2 : (alpha inst / eps inst) * (100 * Q inst) ≤ 100 * Q inst := by nlinarith
    have h3 : (alpha inst / eps inst) * (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat)
        ≤ 100 * Q inst * (inst.W : Rat) := by
      have hd0 : (0 : Rat) ≤ (((inst.gaps i).get j : Nat) : Rat) := Nat.cast_nonneg _
      have h3a : (alpha inst / eps inst) * (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat)
          ≤ (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat) :=
        mul_le_mul_of_nonneg_right h2 hd0
      have h3b : (100 * Q inst) * (((inst.gaps i).get j : Nat) : Rat) ≤ (100 * Q inst) * (inst.W : Rat) :=
        mul_le_mul_of_nonneg_left hdW (by positivity)
      linarith
    have hW0 : (0 : Rat) ≤ (inst.W : Rat) := Nat.cast_nonneg _
    have hQW : (0 : Rat) ≤ Q inst * (inst.W : Rat) := mul_nonneg hQ.le hW0
    have h4 : 100 * Q inst * (inst.W : Rat) ≤ 200 * Q inst * (inst.W : Rat) * prefixProd inst i j.1 := by
      have : (200 * Q inst * (inst.W : Rat)) * (1 / 2) ≤
          (200 * Q inst * (inst.W : Rat)) * prefixProd inst i j.1 :=
        mul_le_mul_of_nonneg_left hP_lo.le (by linarith)
      linarith
    linarith

theorem blkAVal_bounds (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    50 * Q inst - 1 ≤ blkAVal inst i j ∧ blkAVal inst i j ≤ 200 * Q inst * (inst.W : Rat) := by
  unfold blkAVal
  obtain ⟨hcL, hcU⟩ := blkC_bounds inst i j
  obtain ⟨htL, htU⟩ := blkT_bounds inst i j
  constructor <;> linarith

theorem blkAVal_pos (i : Fin inst.k) (j : Fin (inst.gaps i).length) : 0 < blkAVal inst i j := by
  have h1 := (blkAVal_bounds inst i j).1
  have hQ := Q_ge_1000 inst
  linarith

theorem blkAVal_gt_one (i : Fin inst.k) (j : Fin (inst.gaps i).length) : 1 < blkAVal inst i j := by
  have h1 := (blkAVal_bounds inst i j).1
  have hQ := Q_ge_1000 inst
  linarith

theorem blkBVal_pos (i : Fin inst.k) (j : Fin (inst.gaps i).length) : 0 < blkBVal inst i j := by
  unfold blkBVal
  have ht : 0 < blkT inst i j := by linarith [(blkT_bounds inst i j).1]
  have ha := blkAVal_pos inst i j
  exact div_pos ht ha

theorem blkA_mul_blkB (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    blkAVal inst i j * blkBVal inst i j = blkT inst i j := by
  unfold blkBVal
  have ha : blkAVal inst i j ≠ 0 := (blkAVal_pos inst i j).ne'
  field_simp

theorem blk_charge_identity (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    xVal inst * prefixProd inst i j.1 * blkAVal inst i j +
      xVal inst * prefixProd inst i j.1 * blkT inst i j =
      alpha inst * (((inst.gaps i).get j : Nat) : Rat) := by
  have hsum : blkAVal inst i j + blkT inst i j = blkC inst i j := by unfold blkAVal; ring
  have hx := xVal_pos inst
  have hp : 0 < prefixProd inst i j.1 := by linarith [(prefixProd_bounds inst i j.1).1]
  calc xVal inst * prefixProd inst i j.1 * blkAVal inst i j +
        xVal inst * prefixProd inst i j.1 * blkT inst i j
      = xVal inst * prefixProd inst i j.1 * (blkAVal inst i j + blkT inst i j) := by ring
    _ = xVal inst * prefixProd inst i j.1 * blkC inst i j := by rw [hsum]
    _ = alpha inst * (((inst.gaps i).get j : Nat) : Rat) := by
          unfold blkC; field_simp [hx.ne', hp.ne']

/-- Positive multiplier of each pendant/gate vertex (`1` on anchors/seeds). -/
def pendantQ : GadgetRel inst → Rat
  | .gate1 => Q inst
  | .gate2 => gamma inst
  | .blkA i j => blkAVal inst i j
  | .blkB i j => blkBVal inst i j
  | _ => 1

theorem pendantQ_pos (v : GadgetRel inst) : 0 < pendantQ inst v := by
  cases v with
  | gate1 => exact Q_pos inst
  | gate2 => exact gamma_pos inst
  | blkA i j => exact blkAVal_pos inst i j
  | blkB i j => exact blkBVal_pos inst i j
  | _ => norm_num [pendantQ]

/-- Common positive integer base cardinality `B` for all non-seed vertices. -/
def BNat : Nat :=
  Nat.ceil (100 * (1 + Q inst + Finset.univ.sum fun v : GadgetRel inst =>
    pendantQ inst v + 1 / pendantQ inst v))

def B : Rat := (BNat inst : Rat)

theorem B_ge_100 : (100 : Rat) ≤ B inst := by
  unfold B BNat
  have hsum : (0 : Rat) ≤ Finset.univ.sum fun v : GadgetRel inst =>
      pendantQ inst v + 1 / pendantQ inst v :=
    Finset.sum_nonneg fun v _ => by have := pendantQ_pos inst v; positivity
  have hQ := Q_pos inst
  have hceil : 100 * (1 + Q inst + Finset.univ.sum fun v : GadgetRel inst =>
      pendantQ inst v + 1 / pendantQ inst v) ≤ (Nat.ceil _ : Rat) := Nat.le_ceil _
  linarith

theorem B_pos : 0 < B inst := by linarith [B_ge_100 inst]

theorem B_mul_pendantQ_ge_100 (v : GadgetRel inst) : (100 : Rat) ≤ B inst * pendantQ inst v := by
  have hq := pendantQ_pos inst v
  have hterm : pendantQ inst v + 1 / pendantQ inst v ≤
      Finset.univ.sum fun w : GadgetRel inst => pendantQ inst w + 1 / pendantQ inst w :=
    Finset.single_le_sum (f := fun w => pendantQ inst w + 1 / pendantQ inst w)
      (fun w _ => by have := pendantQ_pos inst w; positivity) (Finset.mem_univ v)
  have hQ := Q_pos inst
  have hB : 100 * (1 / pendantQ inst v) ≤ B inst := by
    unfold B BNat
    have hceil : 100 * (1 + Q inst + Finset.univ.sum fun w : GadgetRel inst =>
        pendantQ inst w + 1 / pendantQ inst w) ≤ (Nat.ceil _ : Rat) := Nat.le_ceil _
    linarith
  have hmul := mul_le_mul_of_nonneg_right hB hq.le
  have hcancel : 100 * (1 / pendantQ inst v) * pendantQ inst v = 100 := by
    field_simp [hq.ne']
  linarith

/-- Unscaled integer base cardinalities (`1` on seeds, `B` on all other vertices). -/
def unscaledBaseNat : GadgetRel inst → Nat
  | .hubSeed => 1
  | .selSeed _ => 1
  | _ => BNat inst

def unscaledBase (v : GadgetRel inst) : Rat := (unscaledBaseNat inst v : Rat)

/-- Unscaled edge selectivities indexed by the child vertex of each tree edge. -/
def unscaledSel : GadgetRel inst → Rat
  | .hub => 1
  | .hubSeed => H inst / B inst
  | .gate1 => Q inst / B inst
  | .gate2 => gamma inst / B inst
  | .sel _ => rVal / xVal inst
  | .selSeed _ => xVal inst / B inst
  | .blkA i j => blkAVal inst i j / B inst
  | .blkB i j => blkBVal inst i j / B inst

theorem unscaledBaseNat_ge_one (v : GadgetRel inst) : 1 ≤ unscaledBaseNat inst v := by
  have hB : 1 ≤ BNat inst := by
    have := B_ge_100 inst
    unfold B at this
    exact_mod_cast (by linarith : (1 : Rat) ≤ (BNat inst : Rat))
  cases v <;> simp [unscaledBaseNat, hB]

theorem unscaledBase_pos (v : GadgetRel inst) : 0 < unscaledBase inst v := by
  unfold unscaledBase; exact_mod_cast unscaledBaseNat_ge_one inst v

theorem unscaledSel_pos (v : GadgetRel inst) : 0 < unscaledSel inst v := by
  cases v with
  | hub => norm_num [unscaledSel]
  | hubSeed => exact div_pos (H_pos inst) (B_pos inst)
  | gate1 => exact div_pos (Q_pos inst) (B_pos inst)
  | gate2 => exact div_pos (gamma_pos inst) (B_pos inst)
  | sel _ => exact div_pos (by norm_num [rVal]) (xVal_pos inst)
  | selSeed _ => exact div_pos (xVal_pos inst) (B_pos inst)
  | blkA i j => exact div_pos (blkAVal_pos inst i j) (B_pos inst)
  | blkB i j => exact div_pos (blkBVal_pos inst i j) (B_pos inst)

/-- Positive integer uniform scaling factor `L` ensuring every selectivity lies in `(0, 1]`. -/
def LNat : Nat :=
  Nat.ceil (1 + Finset.univ.sum fun v : GadgetRel inst => unscaledSel inst v)

def LScale : Rat := (LNat inst : Rat)

theorem LNat_ge_one : 1 ≤ LNat inst := by
  have hsum : (0 : Rat) ≤ (Finset.univ.sum fun v : GadgetRel inst => unscaledSel inst v) :=
    Finset.sum_nonneg fun v _ => (unscaledSel_pos inst v).le
  have hceil : 1 + (Finset.univ.sum fun v : GadgetRel inst => unscaledSel inst v) ≤
      (LNat inst : Rat) := Nat.le_ceil _
  exact_mod_cast (by linarith : (1 : Rat) ≤ (LNat inst : Rat))

theorem LScale_pos : 0 < LScale inst := by
  unfold LScale; exact_mod_cast LNat_ge_one inst

/-- Scaled positive integer base cardinalities `L * b_v ∈ ℤ_{≥ 1}`. -/
def scaledBaseNat (v : GadgetRel inst) : Nat := LNat inst * unscaledBaseNat inst v

def scaledBase (v : GadgetRel inst) : Rat := (scaledBaseNat inst v : Rat)

/-- Scaled rational selectivities `f_e / L ∈ (0, 1]`. -/
def scaledSel (v : GadgetRel inst) : Rat := unscaledSel inst v / LScale inst

theorem scaledBaseNat_ge_one (v : GadgetRel inst) : 1 ≤ scaledBaseNat inst v :=
  Nat.mul_pos (LNat_ge_one inst) (unscaledBaseNat_ge_one inst v)

theorem scaledBase_eq (v : GadgetRel inst) :
    scaledBase inst v = LScale inst * unscaledBase inst v := by
  unfold scaledBase scaledBaseNat LScale unscaledBase
  push_cast; rfl

theorem scaledSel_mem_Ioc (v : GadgetRel inst) :
    0 < scaledSel inst v ∧ scaledSel inst v ≤ 1 := by
  unfold scaledSel
  have hL := LScale_pos inst
  have hpos := unscaledSel_pos inst v
  refine ⟨div_pos hpos hL, (div_le_one hL).mpr ?_⟩
  have hle : unscaledSel inst v ≤ (Finset.univ.sum fun w : GadgetRel inst => unscaledSel inst w) :=
    Finset.single_le_sum (f := fun w => unscaledSel inst w)
      (fun w _ => (unscaledSel_pos inst w).le) (Finset.mem_univ v)
  have hceil : 1 + (Finset.univ.sum fun w : GadgetRel inst => unscaledSel inst w) ≤ LScale inst :=
    Nat.le_ceil _
  linarith

/-- Unscaled and scaled hub-and-selector `Problem` instances. -/
def unscaledProblem : Problem (GadgetRel inst) where
  Adj := @gadgetAdj inst
  card := factorizedCard (unscaledBase inst) (unscaledSel inst)

def scaledProblem : Problem (GadgetRel inst) where
  Adj := @gadgetAdj inst
  card := factorizedCard (scaledBase inst) (scaledSel inst)

def scaledCapU : Rat := LScale inst * capU inst

theorem scaledProblem_isTree : (queryGraph (scaledProblem inst)).IsTree :=
  gadget_isTree inst _

/-- Exact scaling bridge: on every valid full plan, `COut (scaledProblem inst) t = L * COut (unscaledProblem inst) t`. -/
theorem scaledProblem_COut_eq (t : JoinTree (GadgetRel inst))
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t) :
    COut (scaledProblem inst) t = LScale inst * COut (unscaledProblem inst) t := by
  induction t with
  | leaf v => simp [COut]
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      obtain ⟨hcross, hcl, hcr⟩ := hc
      obtain ⟨rt, hrt⟩ := exists_treeSubtreeAt_of_valid _ (.join l r) hn ⟨hcross, hcl, hcr⟩
      have hcard : (scaledProblem inst).card (l.leafSet ∪ r.leafSet) =
          LScale inst * (unscaledProblem inst).card (l.leafSet ∪ r.leafSet) := by
        change factorizedCard (scaledBase inst) (scaledSel inst) (l.leafSet ∪ r.leafSet) =
          LScale inst * factorizedCard (unscaledBase inst) (unscaledSel inst) (l.leafSet ∪ r.leafSet)
        have hbf : scaledBase inst = fun v => LScale inst * unscaledBase inst v :=
          funext (scaledBase_eq inst)
        rw [hbf]
        exact factorizedCard_scale (unscaledBase inst) (unscaledSel inst) (LScale_pos inst).ne'
          (by simpa using hrt)
      simp only [COut_join, ihl hnl hcl, ihr hnr hcr, hcard]
      ring

theorem unscaledCard_nonneg (S : Finset (GadgetRel inst)) :
    0 ≤ (unscaledProblem inst).card S := by
  change 0 ≤ factorizedCard (unscaledBase inst) (unscaledSel inst) S
  unfold factorizedCard
  exact mul_nonneg (Finset.prod_nonneg fun v _ => (unscaledBase_pos inst v).le)
    (Finset.prod_nonneg fun v _ => (unscaledSel_pos inst v).le)

/-! ## 5. Exact child multipliers, pair costs, and completeness witness -/

/-- Child-to-parent singleton multiplier `q_v = b_v * f_v`. -/
def qMult (v : GadgetRel inst) : Rat := unscaledBase inst v * unscaledSel inst v

theorem qMult_pos (v : GadgetRel inst) : 0 < qMult inst v :=
  mul_pos (unscaledBase_pos inst v) (unscaledSel_pos inst v)

@[simp] theorem unscaledBase_hub : unscaledBase inst .hub = B inst := rfl
@[simp] theorem unscaledBase_hubSeed : unscaledBase inst .hubSeed = 1 := by
  simp [unscaledBase, unscaledBaseNat]
@[simp] theorem unscaledBase_gate1 : unscaledBase inst .gate1 = B inst := rfl
@[simp] theorem unscaledBase_gate2 : unscaledBase inst .gate2 = B inst := rfl
@[simp] theorem unscaledBase_sel (i : Fin inst.k) : unscaledBase inst (.sel i) = B inst := rfl
@[simp] theorem unscaledBase_selSeed (i : Fin inst.k) : unscaledBase inst (.selSeed i) = 1 := by
  simp [unscaledBase, unscaledBaseNat]
@[simp] theorem unscaledBase_blkA (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    unscaledBase inst (.blkA i j) = B inst := rfl
@[simp] theorem unscaledBase_blkB (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    unscaledBase inst (.blkB i j) = B inst := rfl

@[simp] theorem qMult_hubSeed : qMult inst .hubSeed = H inst / B inst := by
  simp [qMult, unscaledSel]

@[simp] theorem qMult_gate1 : qMult inst .gate1 = Q inst := by
  unfold qMult unscaledSel; rw [unscaledBase_gate1]
  have hB := (B_pos inst).ne'; field_simp [hB]

@[simp] theorem qMult_gate2 : qMult inst .gate2 = gamma inst := by
  unfold qMult unscaledSel; rw [unscaledBase_gate2]
  have hB := (B_pos inst).ne'; field_simp [hB]

@[simp] theorem qMult_sel (i : Fin inst.k) :
    qMult inst (.sel i) = B inst * (rVal / xVal inst) := by
  simp [qMult, unscaledSel]

@[simp] theorem qMult_selSeed (i : Fin inst.k) :
    qMult inst (.selSeed i) = xVal inst / B inst := by
  simp [qMult, unscaledSel]

theorem qMult_sel_pair (i : Fin inst.k) :
    qMult inst (.sel i) * qMult inst (.selSeed i) = rVal := by
  rw [qMult_sel, qMult_selSeed]
  have hB := (B_pos inst).ne'
  have hx := (xVal_pos inst).ne'
  field_simp [hB, hx]

@[simp] theorem qMult_blkA (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    qMult inst (.blkA i j) = blkAVal inst i j := by
  unfold qMult unscaledSel; rw [unscaledBase_blkA]
  have hB := (B_pos inst).ne'; field_simp [hB]

@[simp] theorem qMult_blkB (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    qMult inst (.blkB i j) = blkBVal inst i j := by
  unfold qMult unscaledSel; rw [unscaledBase_blkB]
  have hB := (B_pos inst).ne'; field_simp [hB]

theorem qMult_blk_pair (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
    qMult inst (.blkA i j) * qMult inst (.blkB i j) = blkT inst i j := by
  rw [qMult_blkA, qMult_blkB, blkA_mul_blkB]

/-- Every edge `{v, p}` with `parent v = some p` is a tree subtree rooted at `p`. -/
theorem treeSubtreeAt_pair_of_parent {v p : GadgetRel inst} (hp : parent v = some p) :
    TreeSubtreeAt ({v, p} : Finset (GadgetRel inst)) p := by
  have hlt : depth p < depth v := depth_parent_lt hp
  have hvp : v ≠ p := by intro h; subst h; exact Nat.lt_irrefl _ hlt
  refine ⟨by simp, ?_, ?_⟩
  · cases hpp : parent p with
    | none => trivial
    | some gp =>
        intro hgp
        rcases Finset.mem_insert.mp hgp with h1 | h2
        · have := depth_parent_lt hpp; subst h1; omega
        · have := depth_parent_lt hpp; have := Finset.mem_singleton.mp h2; subst this; omega
  · intro w hw hne
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [hp]
    · exact absurd (Finset.mem_singleton.mp hw') hne

theorem unscaledCard_pair_of_parent {v p : GadgetRel inst} (hp : parent v = some p) :
    (unscaledProblem inst).card {v, p} = unscaledBase inst p * qMult inst v := by
  have hvp : v ≠ p := by intro h; subst h; exact Nat.lt_irrefl _ (depth_parent_lt hp)
  change factorizedCard (unscaledBase inst) (unscaledSel inst) {v, p} = _
  rw [factorizedCard_eq_root_mul_prod _ _ (treeSubtreeAt_pair_of_parent inst hp)]
  have herase : ({v, p} : Finset (GadgetRel inst)).erase p = {v} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩; rfl; exact absurd rfl hne
    · rintro rfl; exact ⟨hvp, Or.inl rfl⟩
  rw [herase, Finset.prod_singleton]
  rfl

theorem card_hub_hubSeed :
    (unscaledProblem inst).card {.hub, .hubSeed} = H inst := by
  rw [Finset.pair_comm, unscaledCard_pair_of_parent inst (v := .hubSeed) (p := .hub) rfl]
  rw [unscaledBase_hub, qMult_hubSeed]
  have hB := (B_pos inst).ne'; field_simp [hB]

theorem card_sel_selSeed (i : Fin inst.k) :
    (unscaledProblem inst).card {.sel i, .selSeed i} = xVal inst := by
  rw [Finset.pair_comm, unscaledCard_pair_of_parent inst (v := .selSeed i) (p := .sel i) rfl]
  rw [unscaledBase_sel, qMult_selSeed]
  have hB := (B_pos inst).ne'; field_simp [hB]

/-- Seed edges are `{hub, hubSeed}` and `{sel i, selSeed i}`. -/
def IsSeedEdge (e : Finset (GadgetRel inst)) : Prop :=
  e = {.hub, .hubSeed} ∨ ∃ i : Fin inst.k, e = {.sel i, .selSeed i}

/-- Every non-seed edge of the gadget tree has unscaled pair cost strictly greater than `2`. -/
theorem card_nonseed_edge_gt_two {v p : GadgetRel inst} (hp : parent v = some p)
    (hns : ¬ IsSeedEdge inst {v, p}) :
    (2 : Rat) < (unscaledProblem inst).card {v, p} := by
  rw [unscaledCard_pair_of_parent inst hp]
  have hB := B_ge_100 inst
  cases v with
  | hub => simp [parent] at hp
  | hubSeed =>
      simp [parent] at hp; subst hp
      exact absurd (Or.inl (Finset.pair_comm _ _)) hns
  | selSeed i =>
      simp [parent] at hp; subst hp
      exact absurd (Or.inr ⟨i, Finset.pair_comm _ _⟩) hns
  | gate1 =>
      simp [parent] at hp; subst hp
      rw [unscaledBase_hub, qMult_gate1]
      have := B_mul_pendantQ_ge_100 inst .gate1
      simp only [pendantQ] at this; linarith
  | gate2 =>
      simp [parent] at hp; subst hp
      rw [unscaledBase_gate1, qMult_gate2]
      have := B_mul_pendantQ_ge_100 inst .gate2
      simp only [pendantQ] at this; linarith
  | sel i =>
      simp [parent] at hp; subst hp
      rw [unscaledBase_hub, qMult_sel]
      have hx_pos := xVal_pos inst
      have hx_le : xVal inst ≤ 1 := by
        have h1 := xVal_le_H inst
        rw [H_eq] at h1
        have hε := eps_le_one_div_1000 inst
        have hε0 := eps_pos inst
        have hn : (1 : Rat) ≤ (inst.numVerts : Rat) + 1 := by
          have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _; linarith
        have hH1 : (eps inst) ^ 2 / (1000 * ((inst.numVerts : Rat) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        linarith
      have hdiv : (1 : Rat) / 4 ≤ rVal / xVal inst := by
        unfold rVal
        rw [le_div_iff₀ hx_pos]; linarith
      have hB2 : (10000 : Rat) ≤ B inst * B inst := by nlinarith
      have hprod : B inst * (B inst * (rVal / xVal inst)) = (B inst * B inst) * (rVal / xVal inst) := by ring
      rw [hprod]
      nlinarith
  | blkA i j =>
      have hp_base : unscaledBase inst p = B inst := by
        rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hp <;> subst hp <;> rfl
      rw [hp_base, qMult_blkA]
      have := B_mul_pendantQ_ge_100 inst (.blkA i j)
      simp only [pendantQ] at this; linarith
  | blkB i j =>
      simp [parent] at hp; subst hp
      rw [unscaledBase_blkA, qMult_blkB]
      have := B_mul_pendantQ_ge_100 inst (.blkB i j)
      simp only [pendantQ] at this; linarith

/-- Key exact algebraic identity: `Q * H * r^k = 1`. -/
theorem Q_mul_H_mul_r_pow : Q inst * H inst * rVal ^ inst.k = 1 := by
  unfold H rVal
  have hQ := (Q_pos inst).ne'
  have h4 : (4 : Rat) ^ inst.k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [one_div, inv_pow]
  field_simp [hQ, h4]

/-- `capU inst < 2` always holds. -/
theorem capU_lt_two : capU inst < 2 := by
  unfold capU
  have hε := eps_le_one_div_1000 inst
  have hε0 := eps_pos inst
  have hT2 : (0 : Rat) ≤ (eps inst) ^ 2 * (inst.target : Rat) ^ 2 / 2 := by positivity
  nlinarith

/-- `capU inst > 1 / 2` always holds. -/
theorem capU_gt_half : (1 : Rat) / 2 < capU inst := by
  unfold capU
  have hεT : eps inst * (inst.target : Rat) ≤ 1 / 1000 := by
    calc eps inst * (inst.target : Rat) ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left (target_le_W inst) (eps_pos inst).le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
  have hεT0 : 0 ≤ eps inst * (inst.target : Rat) := by
    exact mul_nonneg (eps_pos inst).le (Nat.cast_nonneg _)
  have hsq : (eps inst) ^ 2 * (inst.target : Rat) ^ 2 = (eps inst * (inst.target : Rat)) ^ 2 := by ring
  have hε2 : (0 : Rat) ≤ (eps inst) ^ 2 / 4 := by positivity
  nlinarith

/-- Total product of prefix multipliers across all `k` selectors. -/
def totalPrefixProd (choice : Fin inst.k → Nat) : Rat :=
  ∏ i : Fin inst.k, prefixProd inst i (choice i)

/-- Total selected sum `A = ∑_i choiceVal i (choice i)`. -/
def totalChoiceVal (choice : Fin inst.k → Nat) : Nat :=
  ∑ i : Fin inst.k, inst.choiceVal i (choice i)

theorem totalChoiceVal_le_W (choice : Fin inst.k → Nat) :
    (totalChoiceVal inst choice : Rat) ≤ (inst.W : Rat) := by
  have hnat : totalChoiceVal inst choice ≤ inst.W := by
    unfold totalChoiceVal MCSumInstance.W MCSumInstance.choiceVal
    refine Finset.sum_le_sum fun i _ => ?_
    have hsplit : (inst.gaps i).take (choice i) ++ (inst.gaps i).drop (choice i) = inst.gaps i :=
      List.take_append_drop _ _
    have := congrArg List.sum hsplit
    rw [List.sum_append] at this
    omega
  exact_mod_cast hnat

/-- Exact connection between `totalPrefixProd` and `quadratic_well_bounds`. -/
theorem totalPrefixProd_well_bounds (choice : Fin inst.k → Nat) :
    let A : Rat := (totalChoiceVal inst choice : Rat)
    let T : Rat := (inst.target : Rat)
    1 - (eps inst) ^ 2 * T ^ 2 / 2 + (eps inst) ^ 2 * (A - T) ^ 2 / 2 - (eps inst) ^ 2 / 6000 ≤
      alpha inst * A + totalPrefixProd inst choice ∧
    alpha inst * A + totalPrefixProd inst choice ≤
      1 - (eps inst) ^ 2 * T ^ 2 / 2 + (eps inst) ^ 2 * (A - T) ^ 2 / 2 := by
  dsimp only
  let ds : List Nat := (List.finRange inst.k).flatMap fun i => (inst.gaps i).take (choice i)
  have hsum_fm : ∀ (α : Type) (l : List α) (f : α → List Nat),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro α l f; induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hprod_fm : ∀ (α : Type) (l : List α) (f : α → List Rat),
      (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
    intro α l f; induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
  have hfin_sum : ∀ f : Fin inst.k → Nat, ((List.finRange inst.k).map f).sum = ∑ i : Fin inst.k, f i := by
    intro f
    have hnodup : (List.finRange inst.k).Nodup := List.nodup_finRange inst.k
    have hto : (List.finRange inst.k).toFinset = Finset.univ := by
      ext i; simp
    rw [← hto, List.sum_toFinset _ hnodup]
  have hfin_prod : ∀ f : Fin inst.k → Rat, ((List.finRange inst.k).map f).prod = ∏ i : Fin inst.k, f i := by
    intro f
    have hnodup : (List.finRange inst.k).Nodup := List.nodup_finRange inst.k
    have hto : (List.finRange inst.k).toFinset = Finset.univ := by
      ext i; simp
    rw [← hto, List.prod_toFinset _ hnodup]
  have hds_sum : ds.sum = totalChoiceVal inst choice := by
    unfold ds totalChoiceVal MCSumInstance.choiceVal
    rw [hsum_fm, hfin_sum]
  have hds_prod : (ds.map (fun d : Nat => quadPoly (eps inst * (d : Rat)))).prod =
      totalPrefixProd inst choice := by
    unfold ds totalPrefixProd prefixProd
    rw [List.map_flatMap, hprod_fm, hfin_prod]
  have hsum_le : eps inst * (ds.sum : Rat) ≤ 1 := by
    rw [hds_sum]
    calc eps inst * (totalChoiceVal inst choice : Rat)
        ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left (totalChoiceVal_le_W inst choice) (eps_pos inst).le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
      _ ≤ 1 := by norm_num
  obtain ⟨hL, hU⟩ := quadratic_well_bounds (ε := eps inst) (T := (inst.target : Rat))
    (eps_pos inst).le ds hsum_le
  rw [hds_sum, hds_prod] at hL hU
  have hcube : (eps inst * (totalChoiceVal inst choice : Rat)) ^ 3 / 6 ≤ (eps inst) ^ 2 / 6000 := by
    have hA_le := totalChoiceVal_le_W inst choice
    have hA0 : (0 : Rat) ≤ (totalChoiceVal inst choice : Rat) := Nat.cast_nonneg _
    have hmul : eps inst * (totalChoiceVal inst choice : Rat) ≤ eps inst * (inst.W : Rat) :=
      mul_le_mul_of_nonneg_left hA_le (eps_pos inst).le
    have hpow : (eps inst * (totalChoiceVal inst choice : Rat)) ^ 3 ≤
        (eps inst * (inst.W : Rat)) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg (eps_pos inst).le hA0) hmul 3
    have hW3 := eps_cube_W_cube_le inst
    linarith
  unfold alpha
  exact ⟨by linarith, hU⟩

/-- YES-case inequality: if `totalChoiceVal inst choice = inst.target`, then
    `alpha * A + P + eps^2 / 100 < capU`. -/
theorem yes_well_lt_capU {choice : Fin inst.k → Nat}
    (hsol : totalChoiceVal inst choice = inst.target) :
    alpha inst * (totalChoiceVal inst choice : Rat) + totalPrefixProd inst choice +
      (eps inst) ^ 2 / 100 < capU inst := by
  have hU := (totalPrefixProd_well_bounds inst choice).2
  rw [hsol] at hU ⊢
  unfold capU
  have hε2 : 0 < (eps inst) ^ 2 := sq_pos_of_pos (eps_pos inst)
  nlinarith

/-- NO-case inequality: if `totalChoiceVal inst choice ≠ inst.target`, then
    `capU < alpha * A + P`. -/
theorem no_well_gt_capU {choice : Fin inst.k → Nat}
    (hne : totalChoiceVal inst choice ≠ inst.target) :
    capU inst < alpha inst * (totalChoiceVal inst choice : Rat) + totalPrefixProd inst choice := by
  have hL := (totalPrefixProd_well_bounds inst choice).1
  have hdiff_sq : (1 : Rat) ≤ ((totalChoiceVal inst choice : Rat) - (inst.target : Rat)) ^ 2 := by
    have hne_z : ((totalChoiceVal inst choice : Int) - (inst.target : Int)) ≠ 0 := by omega
    have habs : (1 : Int) ≤ |((totalChoiceVal inst choice : Int) - (inst.target : Int))| :=
      Int.one_le_abs hne_z
    have hsq_z : (1 : Int) ≤ ((totalChoiceVal inst choice : Int) - (inst.target : Int)) ^ 2 := by
      have : (1 : Int) * 1 ≤ |((totalChoiceVal inst choice : Int) - (inst.target : Int))| *
          |((totalChoiceVal inst choice : Int) - (inst.target : Int))| :=
        mul_le_mul habs habs (by norm_num) (abs_nonneg _)
      simpa [sq, sq_abs] using this
    exact_mod_cast hsq_z
  unfold capU
  have hε2 : 0 < (eps inst) ^ 2 := sq_pos_of_pos (eps_pos inst)
  nlinarith

/-! ## 6. Completeness: explicit `(k + 1)`-cherry witness plan and attained incumbent -/

/-- Elementary product monotonicity on `Finset`: if `0 ≤ f i ≤ g i` on `S`, then `∏ f ≤ ∏ g`. -/
private theorem finset_prod_le_prod {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → Rat)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (hle : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self _ _)
      have ha_le := hle a (Finset.mem_insert_self _ _)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs_le := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha_le hs_le hs0 (le_trans ha0 ha_le)

/-- Elementary product bound on `Finset`: if `0 ≤ f i ≤ 1` on `S`, then `∏ i ∈ S, f i ≤ 1`. -/
private theorem finset_prod_le_one {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Rat)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self _ _)
      have ha1 := h1 a (Finset.mem_insert_self _ _)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

/-- Elementary `cherries` identities directly from definition. -/
private theorem cherries_join_leaves {α : Type*} [DecidableEq α] (a b : α) :
    (cherries (JoinTree.join (.leaf a) (.leaf b))).length = 1 := rfl

private theorem cherries_join_nonleaf_leaf {α : Type*} [DecidableEq α]
    (a b : JoinTree α) (c : α) :
    cherries (JoinTree.join (.join a b) (.leaf c)) = cherries (.join a b) := by
  change [] ++ (cherries (.join a b) ++ []) = cherries (.join a b)
  simp

private theorem cherries_join_nonleaf_nonleaf {α : Type*} [DecidableEq α]
    (a b c d : JoinTree α) :
    cherries (JoinTree.join (.join a b) (.join c d)) =
      cherries (.join a b) ++ cherries (.join c d) := rfl

/-- Multiplying a tree-connected support by a fresh child leaf multiplies `unscaledProblem.card` by `qMult v`. -/
theorem card_insert_child {S : Finset (GadgetRel inst)} {r v p : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hvNot : v ∉ S) (hp : parent v = some p) (hpS : p ∈ S) :
    TreeSubtreeAt (insert v S) r ∧
      (unscaledProblem inst).card (insert v S) = (unscaledProblem inst).card S * qMult inst v := by
  have hvr : v ≠ r := fun h => hvNot (h ▸ hS.1)
  have hdepth : depth r < depth v := by
    have h1 := depth_le_of_treeSubtreeAt hS p hpS
    have h2 := depth_parent_lt hp
    omega
  have hTree : TreeSubtreeAt (insert v S) r := by
    refine ⟨Finset.mem_insert_of_mem hS.1, ?_, ?_⟩
    · cases hpr : parent r with
      | none => trivial
      | some gp =>
          intro hgp
          rcases Finset.mem_insert.mp hgp with h1 | h2
          · have := depth_parent_lt hpr; subst h1; omega
          · have hnot := hS.2.1; simp [hpr] at hnot; exact hnot h2
    · intro w hw hne
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · simp [hp, Finset.mem_insert_of_mem hpS]
      · have h := hS.2.2 w hwS hne
        cases hpw : parent w with
        | none => simp [hpw] at h
        | some pw => simp [hpw] at h ⊢; exact Or.inr h
  refine ⟨hTree, ?_⟩
  change factorizedCard (unscaledBase inst) (unscaledSel inst) (insert v S) =
    factorizedCard (unscaledBase inst) (unscaledSel inst) S * qMult inst v
  rw [factorizedCard_eq_root_mul_prod _ _ hTree, factorizedCard_eq_root_mul_prod _ _ hS]
  have herase : (insert v S).erase r = insert v (S.erase r) := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hne, rfl | hw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, hw⟩
    · rintro (rfl | ⟨hne, hw⟩)
      · exact ⟨hvr, Or.inl rfl⟩
      · exact ⟨hne, Or.inr hw⟩
  have hvNotErase : v ∉ S.erase r := fun h => hvNot (Finset.mem_of_mem_erase h)
  rw [herase, Finset.prod_insert hvNotErase]
  unfold qMult; ring

/-- Joining a child-rooted subtree onto a parent-rooted subtree multiplies `card` cleanly. -/
theorem card_union_subtree {L R : Finset (GadgetRel inst)} {rL rR p : GadgetRel inst}
    (hL : TreeSubtreeAt L rL) (hR : TreeSubtreeAt R rR) (hdisj : Disjoint L R)
    (hp : parent rR = some p) (hpL : p ∈ L) :
    TreeSubtreeAt (L ∪ R) rL ∧
      (unscaledProblem inst).card (L ∪ R) =
        (unscaledProblem inst).card L * unscaledSel inst rR * (unscaledProblem inst).card R := by
  have hdepth : depth rL < depth rR := by
    have h1 := depth_le_of_treeSubtreeAt hL p hpL
    have h2 := depth_parent_lt hp
    omega
  have hTree : TreeSubtreeAt (L ∪ R) rL := by
    have hcross : ∃ x ∈ L, ∃ y ∈ R, parent y = some x ∨ parent x = some y :=
      ⟨p, hpL, rR, hR.1, Or.inl hp⟩
    rcases treeSubtreeAt_union hL hR hdisj hcross with h1 | h2
    · exact h1
    · have := depth_le_of_treeSubtreeAt h2 rL (Finset.mem_union_left R hL.1)
      omega
  refine ⟨hTree, ?_⟩
  change factorizedCard (unscaledBase inst) (unscaledSel inst) (L ∪ R) =
    factorizedCard (unscaledBase inst) (unscaledSel inst) L * unscaledSel inst rR *
      factorizedCard (unscaledBase inst) (unscaledSel inst) R
  rw [factorizedCard_eq_root_mul_prod _ _ hTree,
    factorizedCard_eq_root_mul_prod _ _ hL,
    factorizedCard_eq_root_mul_prod _ _ hR]
  have hrLNotR : rL ∉ R := Finset.disjoint_left.mp hdisj hL.1
  have herase : (L ∪ R).erase rL = (L.erase rL) ∪ R := by
    ext w; simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr h
    · rintro (⟨hne, h⟩ | h)
      · exact ⟨hne, Or.inl h⟩
      · exact ⟨fun heq => hrLNotR (heq ▸ h), Or.inr h⟩
  have hdisj' : Disjoint (L.erase rL) R := Disjoint.mono_left (Finset.erase_subset _ _) hdisj
  rw [herase, Finset.prod_union hdisj', ← Finset.mul_prod_erase R _ hR.1]
  ring

/-- Prefix product recurrence `prefixProd i (p + 1) = prefixProd i p * blkT i ⟨p, hp⟩`. -/
theorem prefixProd_succ (i : Fin inst.k) (p : Nat) (hp : p < (inst.gaps i).length) :
    prefixProd inst i (p + 1) = prefixProd inst i p * blkT inst i ⟨p, hp⟩ := by
  unfold prefixProd blkT
  rw [List.take_succ_eq_append_getElem hp, List.map_append, List.prod_append]
  simp

/-- Choice-value recurrence `choiceVal i (p + 1) = choiceVal i p + (gaps i)[p]`. -/
theorem choiceVal_succ (i : Fin inst.k) (p : Nat) (hp : p < (inst.gaps i).length) :
    inst.choiceVal i (p + 1) = inst.choiceVal i p + (inst.gaps i).get ⟨p, hp⟩ := by
  unfold MCSumInstance.choiceVal
  rw [List.take_succ_eq_append_getElem hp, List.sum_append]
  simp

/-- Boolean membership for selector `i`'s prefix of `p` complete difference blocks. -/
def inSelPrefix (i : Fin inst.k) (p : Nat) : GadgetRel inst → Bool
  | .sel i' => decide (i' = i)
  | .selSeed i' => decide (i' = i)
  | .blkA i' j => decide (i' = i ∧ j.1 < p)
  | .blkB i' j => decide (i' = i ∧ j.1 < p)
  | _ => false

/-- Support of selector `i`'s prefix of `p` complete difference blocks. -/
def selPrefixSet (i : Fin inst.k) (p : Nat) : Finset (GadgetRel inst) :=
  Finset.univ.filter fun v => inSelPrefix inst i p v = true

/-- Selector `i`'s prefix subtree built recursively on `p ≤ (inst.gaps i).length`. -/
def selSubtree (i : Fin inst.k) : (p : Nat) → p ≤ (inst.gaps i).length → JoinTree (GadgetRel inst)
  | 0, _ => .join (.leaf (.sel i)) (.leaf (.selSeed i))
  | p + 1, hp =>
      let prev := selSubtree i p (by omega)
      let j : Fin (inst.gaps i).length := ⟨p, by omega⟩
      .join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))

theorem selSubtree_spec (i : Fin inst.k) (p : Nat) (hp : p ≤ (inst.gaps i).length) :
    let t := selSubtree inst i p hp
    t.leafSet = selPrefixSet inst i p ∧
    t.leaves.Nodup ∧
    NoCrossProducts (unscaledProblem inst) t ∧
    TreeSubtreeAt t.leafSet (.sel i) ∧
    (unscaledProblem inst).card t.leafSet = xVal inst * prefixProd inst i p ∧
    COut (unscaledProblem inst) t = xVal inst + alpha inst * (inst.choiceVal i p : Rat) ∧
    (cherries t).length = 1 := by
  induction p with
  | zero =>
      dsimp only [selSubtree]
      have hset : (JoinTree.join (.leaf (.sel i)) (.leaf (.selSeed i))).leafSet =
          selPrefixSet inst i 0 := by
        ext v; cases v <;> simp [selPrefixSet, inSelPrefix]
      have htree : TreeSubtreeAt ({.sel i, .selSeed i} : Finset (GadgetRel inst)) (.sel i) := by
        simpa [Finset.pair_comm] using treeSubtreeAt_pair_of_parent inst
          (v := .selSeed i) (p := .sel i) rfl
      have hcard : (unscaledProblem inst).card {.sel i, .selSeed i} =
          xVal inst * prefixProd inst i 0 := by
        rw [card_sel_selSeed]; simp [prefixProd]
      refine ⟨hset, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · refine ⟨⟨.sel i, by simp, .selSeed i, by simp, Or.inl rfl⟩, trivial, trivial⟩
      · simpa using htree
      · simpa using hcard
      · have hp : ({.sel i} ∪ {.selSeed i} : Finset (GadgetRel inst)) = {.sel i, .selSeed i} := by
          ext v; simp
        simp only [COut_join, COut_leaf, JoinTree.leafSet_leaf, hp, card_sel_selSeed]
        simp [MCSumInstance.choiceVal]
      · exact cherries_join_leaves _ _
  | succ p ih =>
      obtain ⟨hset, hnod, hnc, htree, hcard, hcost, hch⟩ := ih (by omega)
      dsimp only [selSubtree]
      let prev := selSubtree inst i p (by omega)
      let j : Fin (inst.gaps i).length := ⟨p, by omega⟩
      have hA_not : GadgetRel.blkA i j ∉ prev.leafSet := by
        rw [hset]; simp [selPrefixSet, inSelPrefix, j]
      have hB_not_prev : GadgetRel.blkB i j ∉ prev.leafSet := by
        rw [hset]; simp [selPrefixSet, inSelPrefix, j]
      have hparA : ∃ pa ∈ prev.leafSet, parent (.blkA i j) = some pa := by
        cases p with
        | zero =>
            refine ⟨.sel i, ?_, rfl⟩
            rw [hset]; simp [selPrefixSet, inSelPrefix]
        | succ q =>
            refine ⟨.blkB i ⟨q, by omega⟩, ?_, rfl⟩
            rw [hset]; simp [selPrefixSet, inSelPrefix]
      obtain ⟨pa, hpa_mem, hpa_eq⟩ := hparA
      have hstepA := card_insert_child inst htree hA_not hpa_eq hpa_mem
      have hB_not_A : GadgetRel.blkB i j ∉ insert (.blkA i j) prev.leafSet := by
        simp [hB_not_prev]
      have hstepB := card_insert_child inst hstepA.1 hB_not_A
        (v := .blkB i j) (p := .blkA i j) rfl (Finset.mem_insert_self _ _)
      have hset' : (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))).leafSet =
          selPrefixSet inst i (p + 1) := by
        ext v
        have hprev_eq : prev.leafSet = selPrefixSet inst i p := hset
        simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, Finset.mem_union,
          Finset.mem_singleton, hprev_eq, selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases v with
        | blkA i' j' =>
            simp only [inSelPrefix, decide_eq_true_eq, GadgetRel.blkA.injEq, reduceCtorEq, or_false]
            constructor
            · rintro (⟨hi, hlt⟩ | ⟨hi, hjeq⟩)
              · exact ⟨hi, by omega⟩
              · subst hi
                have : j' = j := eq_of_heq hjeq
                subst this; exact ⟨rfl, by simp [j]⟩
            · rintro ⟨hi, hlt⟩
              subst hi
              by_cases hjp : j'.1 = p
              · right; exact ⟨rfl, heq_of_eq (Fin.ext hjp)⟩
              · left; exact ⟨rfl, by omega⟩
        | blkB i' j' =>
            simp only [inSelPrefix, decide_eq_true_eq, GadgetRel.blkB.injEq, reduceCtorEq, or_false]
            constructor
            · rintro (⟨hi, hlt⟩ | ⟨hi, hjeq⟩)
              · exact ⟨hi, by omega⟩
              · subst hi
                have : j' = j := eq_of_heq hjeq
                subst this; exact ⟨rfl, by simp [j]⟩
            · rintro ⟨hi, hlt⟩
              subst hi
              by_cases hjp : j'.1 = p
              · right; exact ⟨rfl, heq_of_eq (Fin.ext hjp)⟩
              · left; exact ⟨rfl, by omega⟩
        | _ => simp [inSelPrefix]
      have hnod' : (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))).leaves.Nodup := by
        have hA_not_l : GadgetRel.blkA i j ∉ prev.leaves := by
          simpa [JoinTree.leafSet] using hA_not
        have hB_not_l : GadgetRel.blkB i j ∉ prev.leaves := by
          simpa [JoinTree.leafSet] using hB_not_prev
        simp only [JoinTree.leaves_join, JoinTree.leaves_leaf]
        rw [List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton _, by intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hA_not_l ha⟩
        · intro a ha b hb; simp at hb; subst hb; intro h; subst h
          rcases List.mem_append.mp ha with h1 | h2
          · exact hB_not_l h1
          · simp at h2
      have hnc' : NoCrossProducts (unscaledProblem inst)
          (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))) := by
        refine ⟨⟨.blkA i j, by simp, .blkB i j, by simp, Or.inl rfl⟩,
          ⟨⟨pa, hpa_mem, .blkA i j, by simp, Or.inl hpa_eq⟩, hnc, trivial⟩, trivial⟩
      have hunionA : prev.leafSet ∪ {.blkA i j} = insert (.blkA i j) prev.leafSet := by
        rw [Finset.union_singleton]
      have hunionB : (prev.leafSet ∪ {.blkA i j}) ∪ {.blkB i j} =
          insert (.blkB i j) (insert (.blkA i j) prev.leafSet) := by
        rw [hunionA, Finset.union_singleton]
      have hcardA : (unscaledProblem inst).card (prev.leafSet ∪ {.blkA i j}) =
          xVal inst * prefixProd inst i p * blkAVal inst i j := by
        rw [hunionA, hstepA.2, hcard, qMult_blkA]
      have hcardB : (unscaledProblem inst).card ((prev.leafSet ∪ {.blkA i j}) ∪ {.blkB i j}) =
          xVal inst * prefixProd inst i (p + 1) := by
        rw [hunionB, hstepB.2, hstepA.2, hcard, qMult_blkA, qMult_blkB,
          prefixProd_succ inst i p (by omega)]
        have := blkA_mul_blkB inst i j
        calc xVal inst * prefixProd inst i p * blkAVal inst i j * blkBVal inst i j
            = xVal inst * prefixProd inst i p * (blkAVal inst i j * blkBVal inst i j) := by ring
          _ = xVal inst * prefixProd inst i p * blkT inst i j := by rw [this]
          _ = xVal inst * (prefixProd inst i p * blkT inst i j) := by ring
      have hcost' : COut (unscaledProblem inst)
          (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))) =
          xVal inst + alpha inst * (inst.choiceVal i (p + 1) : Rat) := by
        simp only [COut_join, COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
        rw [hcardA, hcardB, hcost, prefixProd_succ inst i p (by omega),
          choiceVal_succ inst i p (by omega)]
        push_cast
        have hid := blk_charge_identity inst i j
        linarith
      have hch' : (cherries (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j)))).length = 1 := by
        have hprev_nonleaf : ∃ a b, prev = .join a b := by
          cases p with
          | zero => exact ⟨.leaf (.sel i), .leaf (.selSeed i), rfl⟩
          | succ q => exact ⟨_, _, rfl⟩
        rcases hprev_nonleaf with ⟨a, b, hab⟩
        have h1 : cherries (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))) = cherries prev := by
          rw [hab, cherries_join_nonleaf_leaf, cherries_join_nonleaf_leaf]
        rw [h1, hch]
      refine ⟨hset', hnod', hnc', ?_, ?_, hcost', hch'⟩
      · have hL : (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))).leafSet =
            insert (.blkB i j) (insert (.blkA i j) prev.leafSet) := by
          simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, hunionB]
        rw [hL]; exact hstepB.1
      · have hL : (JoinTree.join (.join prev (.leaf (.blkA i j))) (.leaf (.blkB i j))).leafSet =
            (prev.leafSet ∪ {.blkA i j}) ∪ {.blkB i j} := by
          simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf]
        rw [hL]; exact hcardB

/-- Boolean membership for hub plus first `m` selector prefixes. -/
def inHubPrefix (choice : Fin inst.k → Nat) (m : Nat) : GadgetRel inst → Bool
  | .hub => true
  | .hubSeed => true
  | .sel i => decide (i.1 < m)
  | .selSeed i => decide (i.1 < m)
  | .blkA i j => decide (i.1 < m ∧ j.1 < choice i)
  | .blkB i j => decide (i.1 < m ∧ j.1 < choice i)
  | _ => false

/-- Support after merging `{hub, hubSeed}` with the first `m` selector prefixes. -/
def hubPrefixSet (choice : Fin inst.k → Nat) (m : Nat) : Finset (GadgetRel inst) :=
  Finset.univ.filter fun v => inHubPrefix inst choice m v = true

/-- Hub tree after merging the first `m` selector prefix subtrees in index order `0, ..., m - 1`. -/
def hubPrefix (choice : Fin inst.k → Nat) (hch : ∀ i, choice i ≤ (inst.gaps i).length) :
    (m : Nat) → m ≤ inst.k → JoinTree (GadgetRel inst)
  | 0, _ => .join (.leaf .hub) (.leaf .hubSeed)
  | m + 1, hm =>
      .join (hubPrefix choice hch m (by omega))
        (selSubtree inst ⟨m, by omega⟩ (choice ⟨m, by omega⟩) (hch ⟨m, by omega⟩))

theorem hubPrefix_spec (choice : Fin inst.k → Nat) (hch : ∀ i, choice i ≤ (inst.gaps i).length)
    (m : Nat) (hm : m ≤ inst.k) :
    let t := hubPrefix inst choice hch m hm
    t.leafSet = hubPrefixSet inst choice m ∧
    t.leaves.Nodup ∧
    NoCrossProducts (unscaledProblem inst) t ∧
    TreeSubtreeAt t.leafSet .hub ∧
    (unscaledProblem inst).card t.leafSet =
      H inst * rVal ^ m * ∏ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m),
        prefixProd inst i (choice i) ∧
    COut (unscaledProblem inst) t ≤
      ((m + 1 : Nat) : Rat) * H inst + (m : Rat) * xVal inst +
        ∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m),
          alpha inst * (inst.choiceVal i (choice i) : Rat) ∧
    (cherries t).length = m + 1 := by
  induction m with
  | zero =>
      dsimp only [hubPrefix]
      have hset : (JoinTree.join (.leaf .hub) (.leaf .hubSeed)).leafSet =
          hubPrefixSet inst choice 0 := by
        ext v; cases v <;> simp [hubPrefixSet, inHubPrefix]
      have htree : TreeSubtreeAt ({.hub, .hubSeed} : Finset (GadgetRel inst)) .hub := by
        simpa [Finset.pair_comm] using treeSubtreeAt_pair_of_parent inst
          (v := .hubSeed) (p := .hub) rfl
      have hfil : Finset.univ.filter (fun i : Fin inst.k => i.1 < 0) = ∅ := by
        ext i; simp
      have hp0 : ({.hub} ∪ {.hubSeed} : Finset (GadgetRel inst)) = {.hub, .hubSeed} := by
        ext v; simp
      refine ⟨hset, by simp, ⟨⟨.hub, by simp, .hubSeed, by simp, Or.inl rfl⟩, trivial, trivial⟩,
        by simpa only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, hp0] using htree, ?_, ?_,
        cherries_join_leaves _ _⟩
      · simp only [JoinTree.leafSet_join, JoinTree.leafSet_leaf, hp0, hfil, Finset.prod_empty,
          pow_zero, mul_one, card_hub_hubSeed]
      · simp [COut_join, COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf, hp0, hfil,
          card_hub_hubSeed]
  | succ m ih =>
      obtain ⟨hsetL, hnodL, hncL, htreeL, hcardL, hcostL, hchL⟩ := ih (by omega)
      dsimp only [hubPrefix]
      let i0 : Fin inst.k := ⟨m, by omega⟩
      obtain ⟨hsetR, hnodR, hncR, htreeR, hcardR, hcostR, hchR⟩ :=
        selSubtree_spec inst i0 (choice i0) (hch i0)
      let L := hubPrefix inst choice hch m (by omega)
      let R := selSubtree inst i0 (choice i0) (hch i0)
      have hL_eq : L.leafSet = hubPrefixSet inst choice m := hsetL
      have hR_eq : R.leafSet = selPrefixSet inst i0 (choice i0) := hsetR
      have hdisj : Disjoint L.leafSet R.leafSet := by
        rw [Finset.disjoint_left]
        intro v hvL hvR
        rw [hL_eq, hubPrefixSet, Finset.mem_filter] at hvL
        rw [hR_eq, selPrefixSet, Finset.mem_filter] at hvR
        have h1 := hvL.2
        have h2 := hvR.2
        cases v with
        | sel i' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq] at h1 h2
            subst h2; simp [i0] at h1
        | selSeed i' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq] at h1 h2
            subst h2; simp [i0] at h1
        | blkA i' j' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq] at h1 h2
            rcases h2 with ⟨rfl, _⟩; simp [i0] at h1
        | blkB i' j' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq] at h1 h2
            rcases h2 with ⟨rfl, _⟩; simp [i0] at h1
        | _ => simp [inSelPrefix] at h2
      have hhubL : GadgetRel.hub ∈ L.leafSet := by rw [hL_eq]; simp [hubPrefixSet, inHubPrefix]
      have hstep := card_union_subtree inst htreeL htreeR hdisj
        (rR := .sel i0) (p := .hub) rfl hhubL
      have hset' : (JoinTree.join L R).leafSet = hubPrefixSet inst choice (m + 1) := by
        ext v
        simp only [JoinTree.leafSet_join, Finset.mem_union, hL_eq, hR_eq,
          hubPrefixSet, selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases v with
        | sel i' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq]
            constructor
            · rintro (h | rfl); omega; simp [i0]
            · intro h
              by_cases hEq : i'.1 = m
              · right; exact Fin.ext hEq
              · left; omega
        | selSeed i' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq]
            constructor
            · rintro (h | rfl); omega; simp [i0]
            · intro h
              by_cases hEq : i'.1 = m
              · right; exact Fin.ext hEq
              · left; omega
        | blkA i' j' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
              · exact ⟨by omega, h2⟩
              · exact ⟨by simp [i0], h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hEq : i'.1 = m
              · right; have hi : i' = i0 := Fin.ext hEq; subst hi; exact ⟨rfl, h2⟩
              · left; exact ⟨by omega, h2⟩
        | blkB i' j' =>
            simp only [inHubPrefix, inSelPrefix, decide_eq_true_eq]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
              · exact ⟨by omega, h2⟩
              · exact ⟨by simp [i0], h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hEq : i'.1 = m
              · right; have hi : i' = i0 := Fin.ext hEq; subst hi; exact ⟨rfl, h2⟩
              · left; exact ⟨by omega, h2⟩
        | _ => simp [inHubPrefix, inSelPrefix]
      have hnod' : (JoinTree.join L R).leaves.Nodup := by
        rw [JoinTree.leaves_join, List.nodup_append]
        refine ⟨hnodL, hnodR, ?_⟩
        intro a ha b hb hEq; subst hEq
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      have hnc' : NoCrossProducts (unscaledProblem inst) (JoinTree.join L R) := by
        have hselR : GadgetRel.sel i0 ∈ R.leafSet := by rw [hsetR]; simp [selPrefixSet, inSelPrefix]
        exact ⟨⟨.hub, hhubL, .sel i0, hselR, Or.inl rfl⟩, hncL, hncR⟩
      have hfil_ins : Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1) =
          insert i0 (Finset.univ.filter (fun i : Fin inst.k => i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i0, Fin.ext_iff]
        omega
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin inst.k => i.1 < m) := by
        simp [i0]
      have hcard' : (unscaledProblem inst).card (JoinTree.join L R).leafSet =
          H inst * rVal ^ (m + 1) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1),
              prefixProd inst i (choice i) := by
        rw [JoinTree.leafSet_join, hstep.2, hcardL, hcardR, hfil_ins, Finset.prod_insert hi0_not]
        unfold unscaledSel
        have hx := (xVal_pos inst).ne'
        rw [pow_succ]
        field_simp [hx]
      have hcard_le_H : (unscaledProblem inst).card (JoinTree.join L R).leafSet ≤ H inst := by
        rw [hcard']
        have hr_le : rVal ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num [rVal]) (by norm_num [rVal])
        have hprod_le : (∏ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1),
            prefixProd inst i (choice i)) ≤ 1 :=
          finset_prod_le_one _ _
            (fun i _ => by linarith [(prefixProd_bounds inst i (choice i)).1])
            (fun i _ => (prefixProd_bounds inst i (choice i)).2)
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1),
            prefixProd inst i (choice i) :=
          Finset.prod_nonneg fun i _ => by linarith [(prefixProd_bounds inst i (choice i)).1]
        have hH0 := (H_pos inst).le
        have h1 : H inst * rVal ^ (m + 1) ≤ H inst := by nlinarith
        nlinarith
      have hcost' : COut (unscaledProblem inst) (JoinTree.join L R) ≤
          ((m + 2 : Nat) : Rat) * H inst + ((m + 1 : Nat) : Rat) * xVal inst +
            ∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1),
              alpha inst * (inst.choiceVal i (choice i) : Rat) := by
        rw [COut_join, hfil_ins, Finset.sum_insert hi0_not]
        have hcard_le' : (unscaledProblem inst).card (L.leafSet ∪ R.leafSet) ≤ H inst := by
          simpa [JoinTree.leafSet_join] using hcard_le_H
        have hcostL' : COut (unscaledProblem inst) L ≤
            ((m + 1 : Nat) : Rat) * H inst + (m : Rat) * xVal inst +
              ∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m),
                alpha inst * (inst.choiceVal i (choice i) : Rat) := hcostL
        have hcostR' : COut (unscaledProblem inst) R =
            xVal inst + alpha inst * (inst.choiceVal i0 (choice i0) : Rat) := hcostR
        push_cast at hcostL' ⊢
        linarith
      have hch' : (cherries (JoinTree.join L R)).length = m + 2 := by
        have hL_nl : ∃ a b, L = .join a b := by cases m <;> exact ⟨_, _, rfl⟩
        have hR_nl : ∃ c d, R = .join c d := by
          have haux : ∀ p hp, ∃ c d, selSubtree inst i0 p hp = .join c d := fun p hp => by
            cases p <;> exact ⟨_, _, rfl⟩
          exact haux (choice i0) (hch i0)
        rcases hL_nl with ⟨a, b, hab⟩
        rcases hR_nl with ⟨c, d, hcd⟩
        have h1 : cherries (JoinTree.join L R) = cherries L ++ cherries R := by
          rw [hab, hcd, cherries_join_nonleaf_nonleaf]
        rw [h1, List.length_append, hchL, hchR]
      exact ⟨hset', hnod', hnc', by simpa [JoinTree.leafSet_join] using hstep.1, hcard', hcost', hch'⟩

/-- Append remaining suffix blocks `(blkA i j, blkB i j)` for `j ≥ p` onto a tree rooted at `hub`. -/
def appendSelSuffix (i : Fin inst.k) :
    (p : Nat) → JoinTree (GadgetRel inst) → JoinTree (GadgetRel inst)
  | p, base =>
      if hp : p < (inst.gaps i).length then
        let j : Fin (inst.gaps i).length := ⟨p, hp⟩
        appendSelSuffix i (p + 1) (.join (.join base (.leaf (.blkA i j))) (.leaf (.blkB i j)))
      else
        base
termination_by p => (inst.gaps i).length - p

/-- Boolean membership for selector `i`'s suffix blocks starting at `p`. -/
def inSelSuffix (i : Fin inst.k) (p : Nat) : GadgetRel inst → Bool
  | .blkA i' j => decide (i' = i ∧ p ≤ j.1)
  | .blkB i' j => decide (i' = i ∧ p ≤ j.1)
  | _ => false

/-- Boolean membership for suffix blocks across selectors `0, ..., m - 1`. -/
def inAllSuffix (choice : Fin inst.k → Nat) (m : Nat) : GadgetRel inst → Bool
  | .blkA i j => decide (i.1 < m ∧ choice i ≤ j.1)
  | .blkB i j => decide (i.1 < m ∧ choice i ≤ j.1)
  | _ => false

theorem appendSelSuffix_spec (i : Fin inst.k) (p : Nat) (hp : p ≤ (inst.gaps i).length)
    (base : JoinTree (GadgetRel inst))
    (hnod : base.leaves.Nodup) (hnc : NoCrossProducts (unscaledProblem inst) base)
    (htree : TreeSubtreeAt base.leafSet .hub)
    (hnonleaf : ∃ a b, base = .join a b)
    (hcard_le : (unscaledProblem inst).card base.leafSet ≤ gamma inst)
    (hprev : p = 0 ∧ .sel i ∈ base.leafSet ∨
      ∃ hq : p - 1 < (inst.gaps i).length, p ≥ 1 ∧ .blkB i ⟨p - 1, hq⟩ ∈ base.leafSet)
    (hdisj : ∀ j : Fin (inst.gaps i).length, p ≤ j.1 →
      .blkA i j ∉ base.leafSet ∧ .blkB i j ∉ base.leafSet) :
    let t := appendSelSuffix inst i p base
    t.leafSet = base.leafSet ∪ (Finset.univ.filter fun v => inSelSuffix inst i p v = true) ∧
    t.leaves.Nodup ∧
    NoCrossProducts (unscaledProblem inst) t ∧
    TreeSubtreeAt t.leafSet .hub ∧
    (∃ a b, t = .join a b) ∧
    (unscaledProblem inst).card t.leafSet ≤ gamma inst ∧
    COut (unscaledProblem inst) t ≤ COut (unscaledProblem inst) base +
      (((inst.gaps i).length - p : Nat) : Rat) * (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) ∧
    cherries t = cherries base := by
  -- Induction on `rem = (inst.gaps i).length - p`.
  suffices h : ∀ rem (p : Nat) (hp : p ≤ (inst.gaps i).length),
      (inst.gaps i).length - p = rem →
      ∀ (base : JoinTree (GadgetRel inst)),
        base.leaves.Nodup → NoCrossProducts (unscaledProblem inst) base →
        TreeSubtreeAt base.leafSet .hub → (∃ a b, base = .join a b) →
        (unscaledProblem inst).card base.leafSet ≤ gamma inst →
        (p = 0 ∧ .sel i ∈ base.leafSet ∨
          ∃ hq : p - 1 < (inst.gaps i).length, p ≥ 1 ∧ .blkB i ⟨p - 1, hq⟩ ∈ base.leafSet) →
        (∀ j : Fin (inst.gaps i).length, p ≤ j.1 →
          .blkA i j ∉ base.leafSet ∧ .blkB i j ∉ base.leafSet) →
        let t := appendSelSuffix inst i p base
        t.leafSet = base.leafSet ∪ (Finset.univ.filter fun v => inSelSuffix inst i p v = true) ∧
        t.leaves.Nodup ∧
        NoCrossProducts (unscaledProblem inst) t ∧
        TreeSubtreeAt t.leafSet .hub ∧
        (∃ a b, t = .join a b) ∧
        (unscaledProblem inst).card t.leafSet ≤ gamma inst ∧
        COut (unscaledProblem inst) t ≤ COut (unscaledProblem inst) base +
          (rem : Rat) * (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) ∧
        cherries t = cherries base by
    exact h ((inst.gaps i).length - p) p hp rfl base hnod hnc htree hnonleaf hcard_le hprev hdisj
  intro rem
  induction rem with
  | zero =>
      intro p hp hrem base hnod hnc htree hnl hcard_le hprev hdisj
      have hnotlt : ¬ p < (inst.gaps i).length := by omega
      have heq : appendSelSuffix inst i p base = base := by
        unfold appendSelSuffix; simp [hnotlt]
      rw [heq]
      have hempty : (Finset.univ.filter fun v : GadgetRel inst => inSelSuffix inst i p v = true) = ∅ := by
        ext v; cases v with
        | blkA i' j => simp [inSelSuffix]; intro h1; subst h1; omega
        | blkB i' j => simp [inSelSuffix]; intro h1; subst h1; omega
        | _ => simp [inSelSuffix]
      refine ⟨by simp [hempty], hnod, hnc, htree, hnl, hcard_le, by simp, rfl⟩
  | succ rem ih =>
      intro p hp hrem base hnod hnc htree hnl hcard_le hprev hdisj
      have hlt : p < (inst.gaps i).length := by omega
      let j : Fin (inst.gaps i).length := ⟨p, hlt⟩
      let next := JoinTree.join (.join base (.leaf (.blkA i j))) (.leaf (.blkB i j))
      have hunf : appendSelSuffix inst i p base = appendSelSuffix inst i (p + 1) next := by
        conv_lhs => unfold appendSelSuffix
        simp [hlt, next, j]
      have hA_not : GadgetRel.blkA i j ∉ base.leafSet := (hdisj j le_rfl).1
      have hB_not : GadgetRel.blkB i j ∉ base.leafSet := (hdisj j le_rfl).2
      have hparA : ∃ pa ∈ base.leafSet, parent (.blkA i j) = some pa := by
        rcases hprev with ⟨hp0, hsel⟩ | ⟨hq, hp1, hblkB⟩
        · cases p with
          | zero => exact ⟨.sel i, hsel, rfl⟩
          | succ _ => omega
        · cases p with
          | zero => omega
          | succ q => exact ⟨.blkB i ⟨q, hq⟩, hblkB, rfl⟩
      obtain ⟨pa, hpa_mem, hpa_eq⟩ := hparA
      have hstepA := card_insert_child inst htree hA_not hpa_eq hpa_mem
      have hB_not_A : GadgetRel.blkB i j ∉ insert (.blkA i j) base.leafSet := by simp [hB_not]
      have hstepB := card_insert_child inst hstepA.1 hB_not_A
        (v := .blkB i j) (p := .blkA i j) rfl (Finset.mem_insert_self _ _)
      have hunionA : base.leafSet ∪ {.blkA i j} = insert (.blkA i j) base.leafSet := by
        rw [Finset.union_singleton]
      have hunionB : (base.leafSet ∪ {.blkA i j}) ∪ {.blkB i j} =
          insert (.blkB i j) (insert (.blkA i j) base.leafSet) := by
        rw [hunionA, Finset.union_singleton]
      have hcardA_le : (unscaledProblem inst).card (base.leafSet ∪ {.blkA i j}) ≤
          gamma inst * (200 * Q inst * (inst.W : Rat)) := by
        rw [hunionA, hstepA.2, qMult_blkA]
        have haU := (blkAVal_bounds inst i j).2
        have hbase_nn := unscaledCard_nonneg inst base.leafSet
        have ha_nn := (blkAVal_pos inst i j).le
        exact mul_le_mul hcard_le haU ha_nn (gamma_pos inst).le
      have hcardB_le : (unscaledProblem inst).card next.leafSet ≤ gamma inst := by
        have hnl_set : next.leafSet = (base.leafSet ∪ {.blkA i j}) ∪ {.blkB i j} := by
          simp only [next, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
        rw [hnl_set, hunionB, hstepB.2, hstepA.2, qMult_blkA, qMult_blkB]
        have hbase_nn := unscaledCard_nonneg inst base.leafSet
        have hAB : blkAVal inst i j * blkBVal inst i j = blkT inst i j := blkA_mul_blkB inst i j
        have htU := (blkT_bounds inst i j).2
        have ht0 : 0 ≤ blkT inst i j := by linarith [(blkT_bounds inst i j).1]
        calc (unscaledProblem inst).card base.leafSet * blkAVal inst i j * blkBVal inst i j
            = (unscaledProblem inst).card base.leafSet * (blkAVal inst i j * blkBVal inst i j) := by ring
          _ = (unscaledProblem inst).card base.leafSet * blkT inst i j := by rw [hAB]
          _ ≤ gamma inst * 1 := mul_le_mul hcard_le htU ht0 (gamma_pos inst).le
          _ = gamma inst := mul_one _
      have hcost_next : COut (unscaledProblem inst) next ≤
          COut (unscaledProblem inst) base + gamma inst * (1 + 200 * Q inst * (inst.W : Rat)) := by
        have hB' : (unscaledProblem inst).card ((base.leafSet ∪ {.blkA i j}) ∪ {.blkB i j}) ≤ gamma inst := by
          simpa only [next, JoinTree.leafSet_join, JoinTree.leafSet_leaf] using hcardB_le
        simp only [next, COut_join, COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
        linarith
      have hnod_next : next.leaves.Nodup := by
        have hA_l : GadgetRel.blkA i j ∉ base.leaves := by simpa [JoinTree.leafSet] using hA_not
        have hB_l : GadgetRel.blkB i j ∉ base.leaves := by simpa [JoinTree.leafSet] using hB_not
        simp only [next, JoinTree.leaves_join, JoinTree.leaves_leaf]
        rw [List.nodup_append]
        refine ⟨?_, List.nodup_singleton _, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton _, by intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hA_l ha⟩
        · intro a ha b hb; simp at hb; subst hb; intro h; subst h
          rcases List.mem_append.mp ha with h1 | h2
          · exact hB_l h1
          · simp at h2
      have hnc_next : NoCrossProducts (unscaledProblem inst) next :=
        ⟨⟨.blkA i j, by simp, .blkB i j, by simp, Or.inl rfl⟩,
          ⟨⟨pa, hpa_mem, .blkA i j, by simp, Or.inl hpa_eq⟩, hnc, trivial⟩, trivial⟩
      have hch_next : cherries next = cherries base := by
        rcases hnl with ⟨a, b, rfl⟩
        change cherries (JoinTree.join (.join (.join a b) (.leaf (.blkA i j))) (.leaf (.blkB i j))) = _
        rw [cherries_join_nonleaf_leaf, cherries_join_nonleaf_leaf]
      have hrec := ih (p + 1) (by omega) (by omega) next hnod_next hnc_next
        (by
          have hL : next.leafSet = insert (.blkB i j) (insert (.blkA i j) base.leafSet) := by
            simp only [next, JoinTree.leafSet_join, JoinTree.leafSet_leaf, hunionB]
          rw [hL]; exact hstepB.1)
        ⟨_, _, rfl⟩ hcardB_le
        (Or.inr ⟨hlt, by omega, by simp [next, j]⟩)
        (fun j' hj' => by
          have hne : j' ≠ j := fun h => by subst h; simp [j] at hj'
          have hd := hdisj j' (by omega)
          simp [next, hd.1, hd.2, hne])
      rw [hunf]
      obtain ⟨hsetR, hnodR, hncR, htreeR, hnlR, hcardR, hcostR, hchR⟩ := hrec
      refine ⟨?_, hnodR, hncR, htreeR, hnlR, hcardR, ?_, by rw [hchR, hch_next]⟩
      · rw [hsetR]
        ext v
        simp only [next, JoinTree.leafSet_join, JoinTree.leafSet_leaf, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
        cases v with
        | blkA i' j' =>
            simp only [inSelSuffix, decide_eq_true_eq, GadgetRel.blkA.injEq, reduceCtorEq, or_false]
            constructor
            · rintro ((h | ⟨rfl, hjeq⟩) | ⟨rfl, hge⟩)
              · exact Or.inl h
              · refine Or.inr ⟨rfl, ?_⟩; have : j' = j := eq_of_heq hjeq; subst this; simp [j]
              · exact Or.inr ⟨rfl, by omega⟩
            · rintro (h | ⟨rfl, hge⟩)
              · exact Or.inl (Or.inl h)
              · by_cases hEq : j'.1 = p
                · exact Or.inl (Or.inr ⟨rfl, heq_of_eq (Fin.ext hEq)⟩)
                · exact Or.inr ⟨rfl, by omega⟩
        | blkB i' j' =>
            simp only [inSelSuffix, decide_eq_true_eq, GadgetRel.blkB.injEq, reduceCtorEq, or_false]
            constructor
            · rintro ((h | ⟨rfl, hjeq⟩) | ⟨rfl, hge⟩)
              · exact Or.inl h
              · refine Or.inr ⟨rfl, ?_⟩; have : j' = j := eq_of_heq hjeq; subst this; simp [j]
              · exact Or.inr ⟨rfl, by omega⟩
            · rintro (h | ⟨rfl, hge⟩)
              · exact Or.inl (Or.inl h)
              · by_cases hEq : j'.1 = p
                · exact Or.inl (Or.inr ⟨rfl, heq_of_eq (Fin.ext hEq)⟩)
                · exact Or.inr ⟨rfl, by omega⟩
        | _ => simp [inSelSuffix]
      · push_cast; linarith

/-- Append remaining suffix blocks across selectors `0, ..., m - 1`. -/
def appendAllSuffixes (choice : Fin inst.k → Nat) (base : JoinTree (GadgetRel inst)) :
    (m : Nat) → m ≤ inst.k → JoinTree (GadgetRel inst)
  | 0, _ => base
  | m + 1, hm =>
      let i : Fin inst.k := ⟨m, by omega⟩
      appendSelSuffix inst i (choice i) (appendAllSuffixes choice base m (by omega))

/-- Complete `(k + 1)`-cherry witness plan for any valid choice vector `choice`. -/
def witnessPlan (choice : Fin inst.k → Nat) (hch : ∀ i, choice i ≤ (inst.gaps i).length) :
    JoinTree (GadgetRel inst) :=
  let afterHub := hubPrefix inst choice hch inst.k le_rfl
  let afterGate := JoinTree.join (.join afterHub (.leaf .gate1)) (.leaf .gate2)
  appendAllSuffixes inst choice afterGate inst.k le_rfl

/-- Key completeness theorem: for any choice vector `choice`, `witnessPlan` is a valid full
    `(k + 1)`-cherry plan with exact upper bound `COut ≤ α A + P + ε^2 / 100`. -/
theorem witnessPlan_spec (choice : Fin inst.k → Nat) (hch : ∀ i, choice i ≤ (inst.gaps i).length) :
    let t := witnessPlan inst choice hch
    IsValidPlan (unscaledProblem inst) t ∧
    (cherries t).length = inst.k + 1 ∧
    COut (unscaledProblem inst) t ≤
      alpha inst * (totalChoiceVal inst choice : Rat) + totalPrefixProd inst choice +
        (eps inst) ^ 2 / 100 := by
  let afterHub := hubPrefix inst choice hch inst.k le_rfl
  obtain ⟨hsetH, hnodH, hncH, htreeH, hcardH, hcostH, hchH⟩ :=
    hubPrefix_spec inst choice hch inst.k le_rfl
  have hfil_univ : Finset.univ.filter (fun i : Fin inst.k => i.1 < inst.k) = Finset.univ := by
    ext i; simp [i.2]
  rw [hfil_univ] at hcardH hcostH
  have hg1_not : GadgetRel.gate1 ∉ afterHub.leafSet := by rw [hsetH]; simp [hubPrefixSet, inHubPrefix]
  have hg2_not : GadgetRel.gate2 ∉ afterHub.leafSet := by rw [hsetH]; simp [hubPrefixSet, inHubPrefix]
  have hhub_in : GadgetRel.hub ∈ afterHub.leafSet := by rw [hsetH]; simp [hubPrefixSet, inHubPrefix]
  have hstep1 := card_insert_child inst htreeH hg1_not (v := .gate1) (p := .hub) rfl hhub_in
  have hg2_not1 : GadgetRel.gate2 ∉ insert .gate1 afterHub.leafSet := by simp [hg2_not]
  have hstep2 := card_insert_child inst hstep1.1 hg2_not1 (v := .gate2) (p := .gate1) rfl
    (Finset.mem_insert_self _ _)
  let afterGate := JoinTree.join (.join afterHub (.leaf .gate1)) (.leaf .gate2)
  have hunion1 : afterHub.leafSet ∪ {.gate1} = insert .gate1 afterHub.leafSet := by
    rw [Finset.union_singleton]
  have hunion2 : (afterHub.leafSet ∪ {.gate1}) ∪ {.gate2} =
      insert .gate2 (insert .gate1 afterHub.leafSet) := by
    rw [hunion1, Finset.union_singleton]
  have hcard_g1 : (unscaledProblem inst).card (afterHub.leafSet ∪ {.gate1}) =
      totalPrefixProd inst choice := by
    rw [hunion1, hstep1.2, hcardH, qMult_gate1]
    have hqhr := Q_mul_H_mul_r_pow inst
    unfold totalPrefixProd
    calc H inst * rVal ^ inst.k * (∏ i : Fin inst.k, prefixProd inst i (choice i)) * Q inst
        = (Q inst * H inst * rVal ^ inst.k) * ∏ i : Fin inst.k, prefixProd inst i (choice i) := by ring
      _ = 1 * ∏ i : Fin inst.k, prefixProd inst i (choice i) := by rw [hqhr]
      _ = ∏ i : Fin inst.k, prefixProd inst i (choice i) := one_mul _
  have hcard_g2 : (unscaledProblem inst).card afterGate.leafSet =
      totalPrefixProd inst choice * gamma inst := by
    have hag : afterGate.leafSet = (afterHub.leafSet ∪ {.gate1}) ∪ {.gate2} := by
      simp only [afterGate, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
    rw [hag, hunion2, hstep2.2, ← hunion1, hcard_g1, qMult_gate2]
  have hP_le1 : totalPrefixProd inst choice ≤ 1 := by
    unfold totalPrefixProd
    exact finset_prod_le_one _ _
      (fun i _ => by linarith [(prefixProd_bounds inst i (choice i)).1])
      (fun i _ => (prefixProd_bounds inst i (choice i)).2)
  have hcard_g2_le : (unscaledProblem inst).card afterGate.leafSet ≤ gamma inst := by
    rw [hcard_g2]
    have := (gamma_pos inst).le
    nlinarith
  have hnodG : afterGate.leaves.Nodup := by
    have hg1_l : GadgetRel.gate1 ∉ afterHub.leaves := by simpa [JoinTree.leafSet] using hg1_not
    have hg2_l : GadgetRel.gate2 ∉ afterHub.leaves := by simpa [JoinTree.leafSet] using hg2_not
    simp only [afterGate, JoinTree.leaves_join, JoinTree.leaves_leaf]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnodH, List.nodup_singleton _, by intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hg1_l ha⟩
    · intro a ha b hb; simp at hb; subst hb; intro h; subst h
      rcases List.mem_append.mp ha with h1 | h2
      · exact hg2_l h1
      · simp at h2
  have hncG : NoCrossProducts (unscaledProblem inst) afterGate :=
    ⟨⟨.gate1, by simp, .gate2, by simp, Or.inl rfl⟩,
      ⟨⟨.hub, hhub_in, .gate1, by simp, Or.inl rfl⟩, hncH, trivial⟩, trivial⟩
  have hchG : (cherries afterGate).length = inst.k + 1 := by
    have hH_nl : ∃ a b, afterHub = .join a b := by
      have haux : ∀ m hm, ∃ a b, hubPrefix inst choice hch m hm = .join a b := fun m hm => by
        cases m <;> exact ⟨_, _, rfl⟩
      exact haux inst.k le_rfl
    rcases hH_nl with ⟨a, b, hab⟩
    have h1 : cherries afterGate = cherries afterHub := by
      change cherries (JoinTree.join (.join afterHub (.leaf .gate1)) (.leaf .gate2)) = cherries afterHub
      rw [hab, cherries_join_nonleaf_leaf, cherries_join_nonleaf_leaf]
    rw [h1, hchH]
  have htreeG : TreeSubtreeAt afterGate.leafSet .hub := by
    have hag : afterGate.leafSet = insert .gate2 (insert .gate1 afterHub.leafSet) := by
      simp only [afterGate, JoinTree.leafSet_join, JoinTree.leafSet_leaf, hunion2]
    rw [hag]; exact hstep2.1
  have hAH_set : afterHub.leafSet = hubPrefixSet inst choice inst.k := hsetH
  have hAG_set : afterGate.leafSet =
      insert .gate2 (insert .gate1 (hubPrefixSet inst choice inst.k)) := by
    simp only [afterGate, JoinTree.leafSet_join, JoinTree.leafSet_leaf, hAH_set, Finset.union_singleton]
  -- Induct over `m ≤ inst.k` for `appendAllSuffixes`.
  have hall : ∀ (m : Nat) (hm : m ≤ inst.k),
      let t := appendAllSuffixes inst choice afterGate m hm
      t.leafSet = afterGate.leafSet ∪ (Finset.univ.filter fun v => inAllSuffix inst choice m v = true) ∧
      t.leaves.Nodup ∧
      NoCrossProducts (unscaledProblem inst) t ∧
      TreeSubtreeAt t.leafSet .hub ∧
      (∃ a b, t = .join a b) ∧
      (unscaledProblem inst).card t.leafSet ≤ gamma inst ∧
      COut (unscaledProblem inst) t ≤ COut (unscaledProblem inst) afterGate +
        (∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < m),
          (((inst.gaps i).length - choice i : Nat) : Rat)) *
          (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) ∧
      cherries t = cherries afterGate := by
    intro m
    induction m with
    | zero =>
        intro _
        have hempty : (Finset.univ.filter fun v : GadgetRel inst => inAllSuffix inst choice 0 v = true) = ∅ := by
          ext v; cases v <;> simp [inAllSuffix]
        have hfil0 : Finset.univ.filter (fun i : Fin inst.k => i.1 < 0) = ∅ := by ext i; simp
        refine ⟨by simp [appendAllSuffixes, hempty], hnodG, hncG, htreeG, ⟨_, _, rfl⟩,
          hcard_g2_le, by simp [appendAllSuffixes, hfil0], rfl⟩
    | succ m ih =>
        intro hm
        obtain ⟨hsetM, hnodM, hncM, htreeM, hnlM, hcardM, hcostM, hchM⟩ := ih (by omega)
        let i0 : Fin inst.k := ⟨m, by omega⟩
        have hprev_i0 : choice i0 = 0 ∧ .sel i0 ∈ (appendAllSuffixes inst choice afterGate m (by omega)).leafSet ∨
            ∃ hq : choice i0 - 1 < (inst.gaps i0).length,
              choice i0 ≥ 1 ∧
              .blkB i0 ⟨choice i0 - 1, hq⟩ ∈ (appendAllSuffixes inst choice afterGate m (by omega)).leafSet := by
          by_cases hc0 : choice i0 = 0
          · left
            refine ⟨hc0, ?_⟩
            rw [hsetM, Finset.mem_union]; left
            rw [hAG_set]
            apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
            rw [hubPrefixSet, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp [inHubPrefix, i0.2]⟩
          · right
            have hq : choice i0 - 1 < (inst.gaps i0).length := by have := hch i0; omega
            refine ⟨hq, by omega, ?_⟩
            rw [hsetM, Finset.mem_union]; left
            rw [hAG_set]
            apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
            rw [hubPrefixSet, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp [inHubPrefix, i0.2, show choice i0 - 1 < choice i0 by omega]⟩
        have hdisj_i0 : ∀ j : Fin (inst.gaps i0).length, choice i0 ≤ j.1 →
            .blkA i0 j ∉ (appendAllSuffixes inst choice afterGate m (by omega)).leafSet ∧
            .blkB i0 j ∉ (appendAllSuffixes inst choice afterGate m (by omega)).leafSet := by
          intro j hj
          rw [hsetM]
          constructor
          · intro h
            rw [Finset.mem_union, hAG_set] at h
            rcases h with h1 | h2
            · rcases Finset.mem_insert.mp h1 with h | h1
              · cases h
              · rcases Finset.mem_insert.mp h1 with h | h1
                · cases h
                · rw [hubPrefixSet, Finset.mem_filter] at h1
                  have hlt := h1.2
                  simp only [inHubPrefix, decide_eq_true_eq] at hlt
                  omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inAllSuffix,
                decide_eq_true_eq] at h2
              simp [i0] at h2
          · intro h
            rw [Finset.mem_union, hAG_set] at h
            rcases h with h1 | h2
            · rcases Finset.mem_insert.mp h1 with h | h1
              · cases h
              · rcases Finset.mem_insert.mp h1 with h | h1
                · cases h
                · rw [hubPrefixSet, Finset.mem_filter] at h1
                  have hlt := h1.2
                  simp only [inHubPrefix, decide_eq_true_eq] at hlt
                  omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inAllSuffix,
                decide_eq_true_eq] at h2
              simp [i0] at h2
        obtain ⟨hsetS, hnodS, hncS, htreeS, hnlS, hcardS, hcostS, hchS⟩ :=
          appendSelSuffix_spec inst i0 (choice i0) (hch i0)
            (appendAllSuffixes inst choice afterGate m (by omega))
            hnodM hncM htreeM hnlM hcardM hprev_i0 hdisj_i0
        have hfil_ins : Finset.univ.filter (fun i : Fin inst.k => i.1 < m + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin inst.k => i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i0, Fin.ext_iff]
          omega
        have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin inst.k => i.1 < m) := by simp [i0]
        refine ⟨?_, hnodS, hncS, htreeS, hnlS, hcardS, ?_, by dsimp only [appendAllSuffixes]; rw [hchS, hchM]⟩
        · dsimp only [appendAllSuffixes]
          rw [hsetS, hsetM, Finset.union_assoc]
          congr 1
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases v with
          | blkA i' j' =>
              simp only [inAllSuffix, inSelSuffix, decide_eq_true_eq, i0, Fin.ext_iff]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨by omega, h2⟩
                · have hi : i' = i0 := Fin.ext h1; subst hi; exact ⟨by simp [i0], h2⟩
              · rintro ⟨h1, h2⟩
                by_cases hEq : i'.1 = m
                · right; have hi : i' = i0 := Fin.ext hEq; subst hi; exact ⟨rfl, h2⟩
                · left; exact ⟨by omega, h2⟩
          | blkB i' j' =>
              simp only [inAllSuffix, inSelSuffix, decide_eq_true_eq, i0, Fin.ext_iff]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨by omega, h2⟩
                · have hi : i' = i0 := Fin.ext h1; subst hi; exact ⟨by simp [i0], h2⟩
              · rintro ⟨h1, h2⟩
                by_cases hEq : i'.1 = m
                · right; have hi : i' = i0 := Fin.ext hEq; subst hi; exact ⟨rfl, h2⟩
                · left; exact ⟨by omega, h2⟩
          | _ => simp [inAllSuffix, inSelSuffix]
        · dsimp only [appendAllSuffixes]
          rw [hfil_ins, Finset.sum_insert hi0_not]
          linarith
  obtain ⟨hsetF, hnodF, hncF, _, _, _, hcostF, hchF⟩ := hall inst.k le_rfl
  have hfull : (witnessPlan inst choice hch).leafSet = Finset.univ := by
    change (appendAllSuffixes inst choice afterGate inst.k le_rfl).leafSet = Finset.univ
    rw [hsetF, hAG_set]
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true,
      hubPrefixSet, Finset.mem_filter, true_and]
    cases v with
    | hub => left; right; right; rfl
    | hubSeed => left; right; right; rfl
    | gate1 => left; right; left; rfl
    | gate2 => left; left; rfl
    | sel i => left; right; right; simp [inHubPrefix, i.2]
    | selSeed i => left; right; right; simp [inHubPrefix, i.2]
    | blkA i j =>
        by_cases hlt : j.1 < choice i
        · left; right; right; simp [inHubPrefix, i.2, hlt]
        · right; simp [inAllSuffix, i.2, show choice i ≤ j.1 by omega]
    | blkB i j =>
        by_cases hlt : j.1 < choice i
        · left; right; right; simp [inHubPrefix, i.2, hlt]
        · right; simp [inAllSuffix, i.2, show choice i ≤ j.1 by omega]
  refine ⟨⟨⟨hnodF, hfull⟩, hncF⟩, by dsimp only [witnessPlan]; rw [hchF, hchG], ?_⟩
  -- Assemble the final cost upper bound: ≤ α A + P + ε^2 / 100.
  have hcostG : COut (unscaledProblem inst) afterGate ≤
      ((inst.k + 1 : Nat) : Rat) * H inst + (inst.k : Rat) * xVal inst +
        alpha inst * (totalChoiceVal inst choice : Rat) +
        totalPrefixProd inst choice + gamma inst := by
    have hsum_alpha : (∑ i : Fin inst.k, alpha inst * (inst.choiceVal i (choice i) : Rat)) =
        alpha inst * (totalChoiceVal inst choice : Rat) := by
      unfold totalChoiceVal
      rw [← Finset.mul_sum]
      push_cast; rfl
    have hg2' : (unscaledProblem inst).card ((afterHub.leafSet ∪ {.gate1}) ∪ {.gate2}) ≤ gamma inst := by
      simpa only [afterGate, JoinTree.leafSet_join, JoinTree.leafSet_leaf] using hcard_g2_le
    simp only [afterGate, COut_join, COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
    rw [hcard_g1]
    linarith
  have hseeds_le : ((inst.k + 1 : Nat) : Rat) * H inst + (inst.k : Rat) * xVal inst ≤
      (eps inst) ^ 2 / 1000 := by
    have hxH := xVal_le_H inst
    have hk_le : ((2 * inst.k + 1 : Nat) : Rat) ≤ (inst.numVerts : Rat) + 1 := by
      have : 2 * inst.k + 1 ≤ inst.numVerts + 1 := by unfold MCSumInstance.numVerts; omega
      exact_mod_cast this
    have h1 : ((inst.k + 1 : Nat) : Rat) * H inst + (inst.k : Rat) * xVal inst ≤
        ((2 * inst.k + 1 : Nat) : Rat) * H inst := by
      have hk0 : (0 : Rat) ≤ (inst.k : Rat) := Nat.cast_nonneg _
      push_cast; nlinarith
    have h2 : ((2 * inst.k + 1 : Nat) : Rat) * H inst ≤ ((inst.numVerts : Rat) + 1) * H inst :=
      mul_le_mul_of_nonneg_right hk_le (H_pos inst).le
    have h3 : ((inst.numVerts : Rat) + 1) * H inst = (eps inst) ^ 2 / 1000 := by
      rw [H_eq]
      have hn : ((inst.numVerts : Rat) + 1) ≠ 0 := by
        have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _; linarith
      field_simp [hn]
    linarith
  have htail_le : gamma inst +
      (∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.1 < inst.k),
        (((inst.gaps i).length - choice i : Nat) : Rat)) *
        (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) ≤ (eps inst) ^ 2 / 1000 := by
    rw [hfil_univ]
    have hcnt : (∑ i : Fin inst.k, (((inst.gaps i).length - choice i : Nat) : Rat)) + 1 ≤
        (inst.numVerts : Rat) + 1 := by
      have hnat : (∑ i : Fin inst.k, ((inst.gaps i).length - choice i)) ≤ inst.numVerts := by
        have h1 : (∑ i : Fin inst.k, ((inst.gaps i).length - choice i)) ≤
            ∑ i : Fin inst.k, (inst.gaps i).length :=
          Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        unfold MCSumInstance.numVerts; omega
      have : (∑ i : Fin inst.k, (((inst.gaps i).length - choice i : Nat) : Rat)) ≤ (inst.numVerts : Rat) := by
        exact_mod_cast hnat
      linarith
    have hgam_fac : ((inst.numVerts : Rat) + 1) * (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) =
        (eps inst) ^ 2 / 1000 := by
      unfold gamma
      have hn : ((inst.numVerts : Rat) + 1) ≠ 0 := by
        have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _; linarith
      have hQW : 1 + 200 * Q inst * (inst.W : Rat) ≠ 0 := by
        have := Q_pos inst; have : (0 : Rat) ≤ (inst.W : Rat) := Nat.cast_nonneg _; positivity
      field_simp [hn, hQW]
    have hgam_le : gamma inst ≤ gamma inst * (1 + 200 * Q inst * (inst.W : Rat)) := by
      have hg0 := (gamma_pos inst).le
      have hQW : 0 ≤ Q inst * (inst.W : Rat) := mul_nonneg (Q_pos inst).le (Nat.cast_nonneg _)
      nlinarith
    have hfac_nn : 0 ≤ gamma inst * (1 + 200 * Q inst * (inst.W : Rat)) := by
      have := (gamma_pos inst).le; have := Q_pos inst; positivity
    have h1 := mul_le_mul_of_nonneg_right hcnt hfac_nn
    have hdist : gamma inst * (1 + 200 * Q inst * (inst.W : Rat)) +
        (∑ i : Fin inst.k, (((inst.gaps i).length - choice i : Nat) : Rat)) *
          (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) =
        ((∑ i : Fin inst.k, (((inst.gaps i).length - choice i : Nat) : Rat)) + 1) *
          (gamma inst * (1 + 200 * Q inst * (inst.W : Rat))) := by ring
    linarith
  have hε2 : (0 : Rat) ≤ (eps inst) ^ 2 := sq_nonneg _
  change COut (unscaledProblem inst) (appendAllSuffixes inst choice afterGate inst.k le_rfl) ≤ _
  linarith

/-- Completeness (unscaled): any `k-MC-SUM` solution yields a valid `(k + 1)`-cherry full plan
    with `COut < capU`. -/
theorem completeness_unscaled (hsol : inst.HasSolution) :
    ∃ t : JoinTree (GadgetRel inst),
      IsValidPlan (unscaledProblem inst) t ∧
      (cherries t).length = inst.k + 1 ∧
      COut (unscaledProblem inst) t < capU inst := by
  obtain ⟨choice, hch, hsum⟩ := hsol
  obtain ⟨hval, hchLen, hcost⟩ := witnessPlan_spec inst choice hch
  exact ⟨witnessPlan inst choice hch, hval, hchLen,
    lt_of_le_of_lt hcost (yes_well_lt_capU inst hsum)⟩

/-- Attained incumbent (choosing all empty prefixes `0`): valid `(k + 1)`-cherry plan with
    `COut < 2`, and whenever `1 ≤ inst.target` (non-trivial target), `capU < COut < 2`
    (providing the exact same affordable cherry budget `h_D = k + 1` strictly above `capU`). -/
theorem attained_incumbent_unscaled :
    ∃ t : JoinTree (GadgetRel inst),
      IsValidPlan (unscaledProblem inst) t ∧
      (cherries t).length = inst.k + 1 ∧
      COut (unscaledProblem inst) t < 2 ∧
      (1 ≤ inst.target → capU inst < COut (unscaledProblem inst) t) := by
  let zeroChoice : Fin inst.k → Nat := fun _ => 0
  have hch : ∀ i, zeroChoice i ≤ (inst.gaps i).length := fun _ => Nat.zero_le _
  obtain ⟨hval, hchLen, hcost⟩ := witnessPlan_spec inst zeroChoice hch
  have hA0 : totalChoiceVal inst zeroChoice = 0 := by
    simp [totalChoiceVal, MCSumInstance.choiceVal, zeroChoice]
  have hP1 : totalPrefixProd inst zeroChoice = 1 := by
    simp [totalPrefixProd, prefixProd, zeroChoice]
  rw [hA0, hP1] at hcost
  have hε := eps_le_one_div_1000 inst
  have hε0 := eps_pos inst
  refine ⟨witnessPlan inst zeroChoice hch, hval, hchLen, by nlinarith, ?_⟩
  intro hT1
  -- The `gate1` join inside `witnessPlan inst zeroChoice hch` already pays `totalPrefixProd zeroChoice = 1`,
  -- while `capU inst = 1 - ε^2 T^2 / 2 + ε^2 / 4 ≤ 1 - ε^2 / 4 < 1` when `1 ≤ T`.
  have hcap_lt_one : capU inst < 1 := by
    unfold capU
    have hT_ge : (1 : Rat) ≤ (inst.target : Rat) := by exact_mod_cast hT1
    have hT2 : (1 : Rat) ≤ (inst.target : Rat) ^ 2 := by nlinarith
    have hε2 : 0 < (eps inst) ^ 2 := sq_pos_of_pos hε0
    nlinarith
  have hge_one : (1 : Rat) ≤ COut (unscaledProblem inst) (witnessPlan inst zeroChoice hch) := by
    -- By `witnessPlan`'s definition, its `afterGate` subtree contains `.join afterHub (.leaf .gate1)` of card `1`.
    have hsub_gate : ∀ m (hm : m ≤ inst.k) (base : JoinTree (GadgetRel inst)),
        Subtree base (appendAllSuffixes inst zeroChoice base m hm) := by
      intro m
      induction m with
      | zero => intro _ base; exact .refl _
      | succ m ih =>
          intro hm base
          have hsel_sub : ∀ rem p (base' : JoinTree (GadgetRel inst)) (i : Fin inst.k),
              (inst.gaps i).length - p = rem → Subtree base' (appendSelSuffix inst i p base') := by
            intro rem
            induction rem with
            | zero =>
                intro p base' i hrem
                have hnot : ¬ p < (inst.gaps i).length := by omega
                unfold appendSelSuffix; simp [hnot]; exact .refl _
            | succ rem ihr =>
                intro p base' i hrem
                have hlt : p < (inst.gaps i).length := by omega
                have hunf : appendSelSuffix inst i p base' =
                    appendSelSuffix inst i (p + 1)
                      (.join (.join base' (.leaf (.blkA i ⟨p, hlt⟩))) (.leaf (.blkB i ⟨p, hlt⟩))) := by
                  conv_lhs => unfold appendSelSuffix
                  simp [hlt]
                rw [hunf]
                have hstep := ihr (p + 1)
                  (.join (.join base' (.leaf (.blkA i ⟨p, hlt⟩))) (.leaf (.blkB i ⟨p, hlt⟩))) i (by omega)
                have htr : ∀ {a b c : JoinTree (GadgetRel inst)}, Subtree a b → Subtree b c → Subtree a c := by
                  intro a b c hab hbc; induction hbc with
                  | refl => exact hab
                  | left _ ih' => exact .left ih'
                  | right _ ih' => exact .right ih'
                exact htr (.left (.left (.refl _))) hstep
          have htr : ∀ {a b c : JoinTree (GadgetRel inst)}, Subtree a b → Subtree b c → Subtree a c := by
            intro a b c hab hbc; induction hbc with
            | refl => exact hab
            | left _ ih' => exact .left ih'
            | right _ ih' => exact .right ih'
          exact htr (ih (by omega) base) (hsel_sub _ _ _ _ rfl)
    let afterHub := hubPrefix inst zeroChoice hch inst.k le_rfl
    let gateNode := JoinTree.join afterHub (.leaf .gate1)
    let afterGate := JoinTree.join gateNode (.leaf .gate2)
    have hsub_node : Subtree gateNode (witnessPlan inst zeroChoice hch) := by
      have htr : ∀ {a b c : JoinTree (GadgetRel inst)}, Subtree a b → Subtree b c → Subtree a c := by
        intro a b c hab hbc; induction hbc with
        | refl => exact hab
        | left _ ih' => exact .left ih'
        | right _ ih' => exact .right ih'
      exact htr (.left (.refl _)) (hsub_gate inst.k le_rfl afterGate)
    have hcard_gate : (unscaledProblem inst).card gateNode.leafSet = 1 := by
      obtain ⟨hsetH, _, _, htreeH, hcardH, _, _⟩ := hubPrefix_spec inst zeroChoice hch inst.k le_rfl
      have hfil_univ : Finset.univ.filter (fun i : Fin inst.k => i.1 < inst.k) = Finset.univ := by
        ext i; simp [i.2]
      rw [hfil_univ] at hcardH
      have hg1_not : GadgetRel.gate1 ∉ afterHub.leafSet := by rw [hsetH]; simp [hubPrefixSet, inHubPrefix]
      have hhub_in : GadgetRel.hub ∈ afterHub.leafSet := by rw [hsetH]; simp [hubPrefixSet, inHubPrefix]
      have hstep1 := card_insert_child inst htreeH hg1_not (v := .gate1) (p := .hub) rfl hhub_in
      have hunion1 : gateNode.leafSet = insert .gate1 afterHub.leafSet := by
        simp only [gateNode, JoinTree.leafSet_join, JoinTree.leafSet_leaf, Finset.union_singleton]
      rw [hunion1, hstep1.2, hcardH, qMult_gate1]
      have hqhr := Q_mul_H_mul_r_pow inst
      have hprod1 : (∏ i : Fin inst.k, prefixProd inst i (zeroChoice i)) = 1 := by
        simp [prefixProd, zeroChoice]
      rw [hprod1, mul_one]; linarith
    have hnn : ∀ t' : JoinTree (GadgetRel inst), 0 ≤ COut (unscaledProblem inst) t' := by
      intro t'; induction t' with
      | leaf _ => simp
      | join l r ihl ihr => rw [COut_join]; linarith [unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet)]
    have hsub_le : ∀ {s t' : JoinTree (GadgetRel inst)}, Subtree s t' →
        COut (unscaledProblem inst) s ≤ COut (unscaledProblem inst) t' := by
      intro s t' hs; induction hs with
      | refl => exact le_rfl
      | @left l r _ ih' => rw [COut_join]; linarith [unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet), hnn r]
      | @right l r _ ih' => rw [COut_join]; linarith [unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet), hnn l]
    have h1 : (1 : Rat) ≤ COut (unscaledProblem inst) gateNode := by
      rw [← hcard_gate]
      simp only [gateNode, COut_join, COut_leaf, JoinTree.leafSet_join, JoinTree.leafSet_leaf]
      linarith [hnn afterHub]
    exact le_trans h1 (hsub_le hsub_node)
  linarith

/-! ## 7. Soundness and exact reduction equivalence -/

/-! ### 7.1 Subtree cost monotonicity, disjoint subtree sums, and split nodes -/

theorem subtree_noCrossProducts {t s : JoinTree (GadgetRel inst)}
    (hs : Subtree s t) (hc : NoCrossProducts (unscaledProblem inst) t) :
    NoCrossProducts (unscaledProblem inst) s := by
  induction hs with
  | refl => exact hc
  | left _ ih => exact ih hc.2.1
  | right _ ih => exact ih hc.2.2

theorem subtree_leafSet_subset {t s : JoinTree (GadgetRel inst)} (hs : Subtree s t) :
    s.leafSet ⊆ t.leafSet := by
  induction hs with
  | refl => exact Finset.Subset.refl _
  | left _ ih => rw [JoinTree.leafSet_join]; exact ih.trans Finset.subset_union_left
  | right _ ih => rw [JoinTree.leafSet_join]; exact ih.trans Finset.subset_union_right

theorem COut_nonneg_unscaled (t : JoinTree (GadgetRel inst)) :
    0 ≤ COut (unscaledProblem inst) t := by
  induction t with
  | leaf _ => simp
  | join l r ihl ihr =>
      rw [COut_join]
      have := unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet)
      linarith

theorem COut_subtree_le {t s : JoinTree (GadgetRel inst)} (hs : Subtree s t) :
    COut (unscaledProblem inst) s ≤ COut (unscaledProblem inst) t := by
  induction hs with
  | refl => exact le_rfl
  | @left l r _ ih =>
      rw [COut_join]
      have h1 := unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet)
      have h2 := COut_nonneg_unscaled inst r
      linarith
  | @right l r _ ih =>
      rw [COut_join]
      have h1 := unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet)
      have h2 := COut_nonneg_unscaled inst l
      linarith

/-- Any two subtrees of a duplicate-free tree are either nested or leaf-disjoint. -/
theorem subtree_nested_or_disjoint {t s₁ s₂ : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (h1 : Subtree s₁ t) (h2 : Subtree s₂ t) :
    Subtree s₁ s₂ ∨ Subtree s₂ s₁ ∨ Disjoint s₁.leafSet s₂.leafSet := by
  induction t with
  | leaf v =>
      cases h1; cases h2; exact Or.inl (.refl _)
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      have hLR := children_leafSets_disjoint l r hn
      cases h1 with
      | refl => exact Or.inr (Or.inl h2)
      | left h1l =>
          cases h2 with
          | refl => exact Or.inl (.left h1l)
          | left h2l => exact ihl hnl h1l h2l
          | right h2r =>
              exact Or.inr (Or.inr (Disjoint.mono (subtree_leafSet_subset inst h1l)
                (subtree_leafSet_subset inst h2r) hLR))
      | right h1r =>
          cases h2 with
          | refl => exact Or.inl (.right h1r)
          | left h2l =>
              exact Or.inr (Or.inr (Disjoint.mono (subtree_leafSet_subset inst h1r)
                (subtree_leafSet_subset inst h2l) hLR.symm))
          | right h2r => exact ihr hnr h1r h2r

/-- Sum of `COut` over pairwise leaf-disjoint subtrees of `t` is at most `COut t`. -/
theorem sum_COut_disjoint_subtrees {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (sub : ι → JoinTree (GadgetRel inst)) (t : JoinTree (GadgetRel inst))
    (hn : t.leaves.Nodup)
    (hsub : ∀ i ∈ I, Subtree (sub i) t)
    (hnonempty : ∀ i ∈ I, (sub i).leafSet.Nonempty)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sub i).leafSet (sub j).leafSet) :
    ∑ i ∈ I, COut (unscaledProblem inst) (sub i) ≤ COut (unscaledProblem inst) t := by
  classical
  induction t generalizing I with
  | leaf v =>
      by_cases hI : I.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hI
        have hsub0 := hsub i₀ hi₀
        have heq0 : sub i₀ = .leaf v := by
          generalize hs0 : sub i₀ = s0 at hsub0
          cases hsub0; rfl
        have hI_eq : I = {i₀} := by
          ext j; simp only [Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            have hd := hdisj j hj i₀ hi₀ hne
            have hsubJ := hsub j hj
            have heqJ : sub j = .leaf v := by
              generalize hsJ : sub j = sJ at hsubJ
              cases hsubJ; rfl
            rw [heqJ, heq0, JoinTree.leafSet_leaf] at hd
            exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self v) (Finset.mem_singleton_self v)
          · rintro rfl; exact hi₀
        rw [hI_eq, Finset.sum_singleton, heq0]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp
  | join l r ihl ihr =>
      by_cases hroot : ∃ i₀ ∈ I, sub i₀ = .join l r
      · obtain ⟨i₀, hi₀, heq0⟩ := hroot
        have hI_eq : I = {i₀} := by
          ext j; simp only [Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            have hd := hdisj j hj i₀ hi₀ hne
            obtain ⟨x, hx⟩ := hnonempty j hj
            have hx_t : x ∈ (JoinTree.join l r).leafSet :=
              subtree_leafSet_subset inst (hsub j hj) hx
            rw [← heq0] at hx_t
            exact Finset.disjoint_left.mp hd hx hx_t
          · rintro rfl; exact hi₀
        rw [hI_eq, Finset.sum_singleton, heq0]
      · push_neg at hroot
        obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
        have hLR := children_leafSets_disjoint l r hn
        let IL := I.filter fun i => Subtree (sub i) l
        let IR := I.filter fun i => Subtree (sub i) r
        have hsubL : ∀ i ∈ IL, Subtree (sub i) l := fun i hi => (Finset.mem_filter.mp hi).2
        have hsubR : ∀ i ∈ IR, Subtree (sub i) r := fun i hi => (Finset.mem_filter.mp hi).2
        have hIL_sub : IL ⊆ I := Finset.filter_subset _ _
        have hIR_sub : IR ⊆ I := Finset.filter_subset _ _
        have hdisj_LR : Disjoint IL IR := by
          rw [Finset.disjoint_left]
          intro i hiL hiR
          obtain ⟨x, hx⟩ := hnonempty i (hIL_sub hiL)
          exact Finset.disjoint_left.mp hLR
            (subtree_leafSet_subset inst (hsubL i hiL) hx)
            (subtree_leafSet_subset inst (hsubR i hiR) hx)
        have hunion : IL ∪ IR = I := by
          ext i
          simp only [Finset.mem_union, IL, IR, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hi
            have hst := hsub i hi
            generalize hs : sub i = si at hst
            cases hst with
            | refl => exact absurd hs (hroot i hi)
            | left hl => exact Or.inl ⟨hi, hs ▸ hl⟩
            | right hr => exact Or.inr ⟨hi, hs ▸ hr⟩
        have hleL := ihl IL hnl hsubL (fun i hi => hnonempty i (hIL_sub hi))
          (fun i hi j hj => hdisj i (hIL_sub hi) j (hIL_sub hj))
        have hleR := ihr IR hnr hsubR (fun i hi => hnonempty i (hIR_sub hi))
          (fun i hi j hj => hdisj i (hIR_sub hi) j (hIR_sub hj))
        rw [← hunion, Finset.sum_union hdisj_LR, COut_join]
        have hcard0 := unscaledCard_nonneg inst (l.leafSet ∪ r.leafSet)
        linarith

/-- In any duplicate-free tree containing two distinct vertices `u ≠ v`, there exists an internal
    subtree separating `u` and `v` across its two children. -/
theorem exists_split_node {t : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) {u v : GadgetRel inst} (huv : u ≠ v)
    (hu : u ∈ t.leafSet) (hv : v ∈ t.leafSet) :
    ∃ l r : JoinTree (GadgetRel inst), Subtree (.join l r) t ∧
      ((u ∈ l.leafSet ∧ v ∈ r.leafSet) ∨ (u ∈ r.leafSet ∧ v ∈ l.leafSet)) := by
  induction t with
  | leaf w =>
      simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
  | join l r ihl ihr =>
      obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
      simp only [JoinTree.leafSet_join, Finset.mem_union] at hu hv
      rcases hu with huL | huR <;> rcases hv with hvL | hvR
      · obtain ⟨l', r', hsub, hsep⟩ := ihl hnl huL hvL
        exact ⟨l', r', .left hsub, hsep⟩
      · exact ⟨l, r, .refl _, Or.inl ⟨huL, hvR⟩⟩
      · exact ⟨l, r, .refl _, Or.inr ⟨huR, hvL⟩⟩
      · obtain ⟨l', r', hsub, hsep⟩ := ihr hnr huR hvR
        exact ⟨l', r', .right hsub, hsep⟩

/-- Minimal non-leaf subtree containing a vertex `u` (when `t` itself is a non-leaf containing `u`):
    one of its two children is `.leaf u`. -/
theorem exists_leaf_join_of_nonleaf {t : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) {u : GadgetRel inst} (hu : u ∈ t.leafSet)
    (hnl : ∃ a b, t = .join a b) :
    ∃ s : JoinTree (GadgetRel inst),
      (Subtree (.join (.leaf u) s) t ∨ Subtree (.join s (.leaf u)) t) := by
  induction t with
  | leaf w => rcases hnl with ⟨_, _, h⟩; cases h
  | join l r ihl ihr =>
      obtain ⟨hnl', hnr', _⟩ := List.nodup_append.mp hn
      simp only [JoinTree.leafSet_join, Finset.mem_union] at hu
      rcases hu with huL | huR
      · cases l with
        | leaf w =>
            simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at huL
            subst huL
            exact ⟨r, Or.inl (.refl _)⟩
        | join a b =>
            obtain ⟨s, hs | hs⟩ := ihl hnl' huL ⟨a, b, rfl⟩
            · exact ⟨s, Or.inl (.left hs)⟩
            · exact ⟨s, Or.inr (.left hs)⟩
      · cases r with
        | leaf w =>
            simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at huR
            subst huR
            exact ⟨l, Or.inr (.refl _)⟩
        | join a b =>
            obtain ⟨s, hs | hs⟩ := ihr hnr' huR ⟨a, b, rfl⟩
            · exact ⟨s, Or.inl (.right hs)⟩
            · exact ⟨s, Or.inr (.right hs)⟩

/-- Every cherry of a valid tree with `COut < 2` is a seed edge. -/
theorem cherry_isSeedEdge_of_lt_two {t : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2) {e : Finset (GadgetRel inst)}
    (he : e ∈ cherries t) : IsSeedEdge inst e := by
  have hm := cherryMatching (p := unscaledProblem inst) (unscaledCard_nonneg inst) hn hc
  have hEdge : EdgeWithin (unscaledProblem inst) t.leafSet e := hm.1 e he
  have hsum : ((cherries t).map (unscaledProblem inst).card).sum ≤ COut (unscaledProblem inst) t :=
    hm.2.2
  have hle : (unscaledProblem inst).card e ≤ COut (unscaledProblem inst) t := by
    have hmem : (unscaledProblem inst).card e ∈ (cherries t).map (unscaledProblem inst).card :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have hnn : ∀ x ∈ (cherries t).map (unscaledProblem inst).card, 0 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨e', _, rfl⟩
      exact unscaledCard_nonneg inst e'
    have hsingle : ∀ (l : List Rat) (x : Rat), x ∈ l → (∀ y ∈ l, 0 ≤ y) → x ≤ l.sum := by
      intro l x hx hnn'
      induction l with
      | nil => cases hx
      | cons a rest ih =>
          rcases List.mem_cons.mp hx with rfl | hrest
          · have : 0 ≤ rest.sum := List.sum_nonneg fun y hy => hnn' y (by simp [hy])
            simp; linarith
          · have ha0 : 0 ≤ a := hnn' a (by simp)
            have h1 := ih hrest (fun y hy => hnn' y (by simp [hy]))
            simp; linarith
    exact le_trans (hsingle _ _ hmem hnn) hsum
  obtain ⟨a, _, b, _, hab, hadj, rfl⟩ := hEdge
  by_contra hns
  rcases hadj with hba | hab'
  · have hgt := card_nonseed_edge_gt_two inst hba (by simpa [Finset.pair_comm] using hns)
    rw [Finset.pair_comm] at hgt
    linarith
  · have hgt := card_nonseed_edge_gt_two inst hab' hns
    linarith

/-- Every non-leaf subtree of a valid plan with `COut < 2` contains a seed edge. -/
theorem nonleaf_contains_seed {t s : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2)
    (hs : Subtree s t) (hnl : ∃ a b, s = .join a b) :
    ∃ e : Finset (GadgetRel inst), IsSeedEdge inst e ∧ e ⊆ s.leafSet := by
  have hne : cherries s ≠ [] := by
    intro hemp
    have hleaf := (cherries_eq_nil_iff s).mp hemp
    rcases hleaf with ⟨v, rfl⟩
    rcases hnl with ⟨_, _, h⟩; cases h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have he_t : e ∈ cherries t := (cherries_sublist_of_subtree hs).subset he
  have hseed := cherry_isSeedEdge_of_lt_two inst hn hc hcost he_t
  have hsub_s : e ⊆ s.leafSet := by
    have hns := subtree_nodup hs hn
    have hcs := subtree_noCrossProducts inst hs hc
    have hms := cherryMatching (p := unscaledProblem inst) (unscaledCard_nonneg inst) hns hcs
    exact (hms.1 e he).subset
  exact ⟨e, hseed, hsub_s⟩

/-! ### 7.2 Branch classification and exact hub-support lower bounds -/

/-- Branch membership: `inGateBranch v` iff `v ∈ {gate1, gate2}`. -/
def inGateBranch : GadgetRel inst → Prop
  | .gate1 | .gate2 => True
  | _ => False

/-- Branch membership: `inSelBranch i v` iff `v` belongs to selector `i`'s subtree. -/
def inSelBranch (i : Fin inst.k) : GadgetRel inst → Prop
  | .sel i' => i' = i
  | .selSeed i' => i' = i
  | .blkA i' _ => i' = i
  | .blkB i' _ => i' = i
  | _ => False

theorem parent_preserves_gateBranch {v p : GadgetRel inst} (hp : parent v = some p)
    (hpNotHub : p ≠ .hub) : inGateBranch inst v ↔ inGateBranch inst p := by
  cases v with
  | hub => simp [parent] at hp
  | hubSeed => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | gate1 => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | gate2 => simp [parent] at hp; subst hp; simp [inGateBranch]
  | sel _ => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | selSeed _ => simp [parent] at hp; subst hp; simp [inGateBranch]
  | blkA i j =>
      rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hp <;> subst hp <;> simp [inGateBranch]
  | blkB i j => simp [parent] at hp; subst hp; simp [inGateBranch]

theorem parent_preserves_selBranch (i : Fin inst.k) {v p : GadgetRel inst}
    (hp : parent v = some p) (hpNotHub : p ≠ .hub) :
    inSelBranch inst i v ↔ inSelBranch inst i p := by
  cases v with
  | hub => simp [parent] at hp
  | hubSeed => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | gate1 => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | gate2 => simp [parent] at hp; subst hp; simp [inSelBranch]
  | sel _ => simp [parent] at hp; subst hp; exact absurd rfl hpNotHub
  | selSeed _ => simp [parent] at hp; subst hp; simp [inSelBranch]
  | blkA i' j =>
      rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hp <;> subst hp <;> simp [inSelBranch]
  | blkB i' j => simp [parent] at hp; subst hp; simp [inSelBranch]

/-- Any tree-connected support avoiding `hub` and containing a gate vertex lies inside `{gate1, gate2}`. -/
theorem subtree_avoiding_hub_gate {S : Finset (GadgetRel inst)} {r : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hNoHub : .hub ∉ S) {w : GadgetRel inst} (hw : w ∈ S)
    (hgate : inGateBranch inst w) : ∀ v ∈ S, inGateBranch inst v := by
  have hr : inGateBranch inst r := by
    have haux : ∀ d (x : GadgetRel inst), depth x = d → x ∈ S → inGateBranch inst x → inGateBranch inst r := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro x hdx hxS hxg
          by_cases hxr : x = r
          · subst hxr; exact hxg
          · cases hp : parent x with
            | none => exact absurd ((parent_eq_none_iff x).mp hp) (fun h => hNoHub (h ▸ hxS))
            | some p =>
                have hpS := treeSubtreeAt_parent_mem hS hxS hxr hp
                have hpNotHub : p ≠ .hub := fun h => hNoHub (h ▸ hpS)
                have hpg : inGateBranch inst p := (parent_preserves_gateBranch inst hp hpNotHub).mp hxg
                exact ih (depth p) (hdx ▸ depth_parent_lt hp) p rfl hpS hpg
    exact haux (depth w) w rfl hw hgate
  intro v hvS
  have haux2 : ∀ d (x : GadgetRel inst), depth x = d → x ∈ S → inGateBranch inst x := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro x hdx hxS
        by_cases hxr : x = r
        · subst hxr; exact hr
        · cases hp : parent x with
          | none => exact absurd ((parent_eq_none_iff x).mp hp) (fun h => hNoHub (h ▸ hxS))
          | some p =>
              have hpS := treeSubtreeAt_parent_mem hS hxS hxr hp
              have hpNotHub : p ≠ .hub := fun h => hNoHub (h ▸ hpS)
              have hpg := ih (depth p) (hdx ▸ depth_parent_lt hp) p rfl hpS
              exact (parent_preserves_gateBranch inst hp hpNotHub).mpr hpg
  exact haux2 (depth v) v rfl hvS

/-- Any tree-connected support avoiding `hub` and containing a vertex of selector `i`'s branch
    lies entirely inside selector `i`'s branch. -/
theorem subtree_avoiding_hub_sel (i : Fin inst.k) {S : Finset (GadgetRel inst)} {r : GadgetRel inst}
    (hS : TreeSubtreeAt S r) (hNoHub : .hub ∉ S) {w : GadgetRel inst} (hw : w ∈ S)
    (hsel : inSelBranch inst i w) : ∀ v ∈ S, inSelBranch inst i v := by
  have hr : inSelBranch inst i r := by
    have haux : ∀ d (x : GadgetRel inst), depth x = d → x ∈ S → inSelBranch inst i x → inSelBranch inst i r := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro x hdx hxS hxg
          by_cases hxr : x = r
          · subst hxr; exact hxg
          · cases hp : parent x with
            | none => exact absurd ((parent_eq_none_iff x).mp hp) (fun h => hNoHub (h ▸ hxS))
            | some p =>
                have hpS := treeSubtreeAt_parent_mem hS hxS hxr hp
                have hpNotHub : p ≠ .hub := fun h => hNoHub (h ▸ hpS)
                have hpg : inSelBranch inst i p := (parent_preserves_selBranch inst i hp hpNotHub).mp hxg
                exact ih (depth p) (hdx ▸ depth_parent_lt hp) p rfl hpS hpg
    exact haux (depth w) w rfl hw hsel
  intro v hvS
  have haux2 : ∀ d (x : GadgetRel inst), depth x = d → x ∈ S → inSelBranch inst i x := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro x hdx hxS
        by_cases hxr : x = r
        · subst hxr; exact hr
        · cases hp : parent x with
          | none => exact absurd ((parent_eq_none_iff x).mp hp) (fun h => hNoHub (h ▸ hxS))
          | some p =>
              have hpS := treeSubtreeAt_parent_mem hS hxS hxr hp
              have hpNotHub : p ≠ .hub := fun h => hNoHub (h ▸ hpS)
              have hpg := ih (depth p) (hdx ▸ depth_parent_lt hp) p rfl hpS
              exact (parent_preserves_selBranch inst i hp hpNotHub).mpr hpg
  exact haux2 (depth v) v rfl hvS

/-- Product of `blkT` over any subset of complete blocks across all selectors is strictly `> 1 / 2`. -/
theorem prod_complete_blocks_gt_half (S : Finset (GadgetRel inst)) :
    (1 : Rat) / 2 <
      ∏ i : Fin inst.k, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j := by
  let ds : List Nat := (List.finRange inst.k).flatMap fun i =>
    ((List.finRange (inst.gaps i).length).filter fun j =>
      decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)).map fun j => (inst.gaps i).get j
  let us : List Rat := ds.map fun d : Nat => eps inst * (d : Rat)
  have hsum_fm : ∀ (α : Type) (l : List α) (f : α → List Nat),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro α l f; induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hprod_fm : ∀ (α : Type) (l : List α) (f : α → List Rat),
      (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
    intro α l f; induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
  have hfin_prod : ∀ {n : Nat} (p : Fin n → Bool) (f : Fin n → Rat),
      (((List.finRange n).filter p).map f).prod =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => p j = true), f j := by
    intro n p f
    have hnod : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
    have hto : ((List.finRange n).filter p).toFinset =
        Finset.univ.filter (fun j : Fin n => p j = true) := by
      ext j; simp
    rw [← hto, List.prod_toFinset _ hnod]
  have hfin_prod_all : ∀ {n : Nat} (f : Fin n → Rat),
      ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
    intro n f
    have hnod := List.nodup_finRange n
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [← hto, List.prod_toFinset _ hnod]
  have hfin_sum_all : ∀ {n : Nat} (f : Fin n → Nat),
      ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
    intro n f
    have hnod := List.nodup_finRange n
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [← hto, List.sum_toFinset _ hnod]
  have hds_sum_le : ds.sum ≤ inst.W := by
    unfold ds MCSumInstance.W
    rw [hsum_fm, hfin_sum_all]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : ((List.finRange (inst.gaps i).length).filter fun j =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)).Sublist
        (List.finRange (inst.gaps i).length) := List.filter_sublist
    have hmap_sub := hsub.map fun j => (inst.gaps i).get j
    have hle : (((List.finRange (inst.gaps i).length).filter fun j =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)).map fun j => (inst.gaps i).get j).sum
        ≤ ((List.finRange (inst.gaps i).length).map fun j => (inst.gaps i).get j).sum :=
      hmap_sub.sum_le_sum (fun _ _ => Nat.zero_le _)
    have hofFn : ((List.finRange (inst.gaps i).length).map fun j => (inst.gaps i).get j) = inst.gaps i := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro m hm1 hm2; simp
    rwa [hofFn] at hle
  have hus_sum : us.sum = eps inst * (ds.sum : Rat) := by
    have haux : ∀ l : List Nat, (l.map fun d : Nat => eps inst * (d : Rat)).sum =
        eps inst * (l.sum : Rat) := by
      intro l; induction l with
      | nil => simp
      | cons d rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
    exact haux ds
  have hus_nn : ∀ u ∈ us, 0 ≤ u := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, _, rfl⟩
    exact mul_nonneg (eps_pos inst).le (Nat.cast_nonneg _)
  have hsum_le : us.sum ≤ 1 / 1000 := by
    rw [hus_sum]
    have hW_le : (ds.sum : Rat) ≤ (inst.W : Rat) := by exact_mod_cast hds_sum_le
    calc eps inst * (ds.sum : Rat) ≤ eps inst * (inst.W : Rat) :=
          mul_le_mul_of_nonneg_left hW_le (eps_pos inst).le
      _ ≤ 1 / 1000 := eps_mul_W_le inst
  obtain ⟨hL, _⟩ := list_prod_quadPoly_bounds us hus_nn (by linarith)
  have hsum0 : 0 ≤ us.sum := List.sum_nonneg hus_nn
  have hqL : (1 : Rat) / 2 < quadPoly us.sum - us.sum ^ 3 / 6 := by
    unfold quadPoly; nlinarith
  have hprod_eq : (us.map quadPoly).prod =
      ∏ i : Fin inst.k, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j := by
    have hmap : us.map quadPoly =
        (List.finRange inst.k).flatMap fun i =>
          ((List.finRange (inst.gaps i).length).filter fun j =>
            decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)).map fun j => blkT inst i j := by
      simp only [us, ds, List.map_flatMap, List.map_map, Function.comp_def, blkT]
    rw [hmap, hprod_fm, hfin_prod_all]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hfin_prod _ (fun j => blkT inst i j)
  rw [← hprod_eq]
  exact lt_of_lt_of_le hqL hL

/-- Exact factorization of `unscaledProblem.card S` on any tree-connected support `S` rooted at `hub`
    and avoiding `{gate1, gate2}`:
    `card S = (if hubSeed ∈ S then H else B) * ∏_i selFactor(S, i) * ∏_{i,j} blkFactor(S, i, j)`. -/
def hubSeedFactor (S : Finset (GadgetRel inst)) : Rat :=
  if .hubSeed ∈ S then H inst else B inst

def selFactor (S : Finset (GadgetRel inst)) (i : Fin inst.k) : Rat :=
  if .sel i ∈ S then
    if .selSeed i ∈ S then rVal else B inst * (rVal / xVal inst)
  else 1

def blkFactor (S : Finset (GadgetRel inst)) (i : Fin inst.k) (j : Fin (inst.gaps i).length) : Rat :=
  if .blkA i j ∈ S then
    if .blkB i j ∈ S then blkT inst i j else blkAVal inst i j
  else 1

theorem card_hub_support_eq {S : Finset (GadgetRel inst)}
    (hS : TreeSubtreeAt S .hub) (hg1 : .gate1 ∉ S) (hg2 : .gate2 ∉ S) :
    (unscaledProblem inst).card S =
      hubSeedFactor inst S *
      (∏ i : Fin inst.k, selFactor inst S i) *
      (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j) := by
  change factorizedCard (unscaledBase inst) (unscaledSel inst) S = _
  rw [factorizedCard_eq_root_mul_prod _ _ hS, unscaledBase_hub]
  -- Rewrite `∏_{v ∈ S.erase hub} qMult v` as `∏_{v ∈ univ} (if v ∈ S.erase hub then qMult v else 1)`.
  have hprod_all : (∏ v ∈ S.erase .hub, qMult inst v) =
      ∏ v : GadgetRel inst, if v ∈ S.erase .hub then qMult inst v else 1 := by
    rw [← Finset.prod_filter]
    congr 1; ext v; simp
  change B inst * (∏ v ∈ S.erase .hub, qMult inst v) = _
  rw [hprod_all]
  -- Decompose `∏_{v : GadgetRel inst}` via `gadgetRelEquiv inst`.
  have hfin4 : ∀ f : Fin 4 → Rat, (∏ i : Fin 4, f i) = f 0 * f 1 * f 2 * f 3 := by
    intro f
    have h4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [h4]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  rw [← Equiv.prod_comp (gadgetRelEquiv inst).symm]
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, hfin4]
  -- Simplify the 4 hub/gate vertices (`hub`, `hubSeed`, `gate1`, `gate2`).
  have h0 : ((gadgetRelEquiv inst).symm (Sum.inl 0)) = .hub := rfl
  have h1 : ((gadgetRelEquiv inst).symm (Sum.inl 1)) = .hubSeed := rfl
  have h2 : ((gadgetRelEquiv inst).symm (Sum.inl 2)) = .gate1 := rfl
  have h3 : ((gadgetRelEquiv inst).symm (Sum.inl 3)) = .gate2 := rfl
  have hs0 : ((gadgetRelEquiv inst).symm (Sum.inl 0)) ∉ S.erase .hub := by simp [h0]
  have hs2 : ((gadgetRelEquiv inst).symm (Sum.inl 2)) ∉ S.erase .hub := by simp [h2, hg1]
  have hs3 : ((gadgetRelEquiv inst).symm (Sum.inl 3)) ∉ S.erase .hub := by simp [h3, hg2]
  have h4prod :
      (if (gadgetRelEquiv inst).symm (Sum.inl 0) ∈ S.erase .hub then
        qMult inst ((gadgetRelEquiv inst).symm (Sum.inl 0)) else 1) *
      (if (gadgetRelEquiv inst).symm (Sum.inl 1) ∈ S.erase .hub then
        qMult inst ((gadgetRelEquiv inst).symm (Sum.inl 1)) else 1) *
      (if (gadgetRelEquiv inst).symm (Sum.inl 2) ∈ S.erase .hub then
        qMult inst ((gadgetRelEquiv inst).symm (Sum.inl 2)) else 1) *
      (if (gadgetRelEquiv inst).symm (Sum.inl 3) ∈ S.erase .hub then
        qMult inst ((gadgetRelEquiv inst).symm (Sum.inl 3)) else 1) =
      (if GadgetRel.hubSeed ∈ S.erase .hub then qMult inst .hubSeed else 1) := by
    simp only [hs0, hs2, hs3, ↓reduceIte, one_mul, mul_one]; rfl
  rw [h4prod]
  -- Combine `B * (if hubSeed ∈ S then H/B else 1) = hubSeedFactor S`.
  have hhs : B inst * (if GadgetRel.hubSeed ∈ S.erase .hub then qMult inst .hubSeed else 1) =
      hubSeedFactor inst S := by
    unfold hubSeedFactor
    by_cases hh : GadgetRel.hubSeed ∈ S
    · have hmem : GadgetRel.hubSeed ∈ S.erase .hub := Finset.mem_erase.mpr ⟨by simp, hh⟩
      simp only [hmem, hh, ↓reduceIte, qMult_hubSeed]
      have hB := (B_pos inst).ne'; field_simp [hB]
    · have hnmem : GadgetRel.hubSeed ∉ S.erase .hub := fun h => hh (Finset.mem_of_mem_erase h)
      simp [hnmem, hh]
  -- Combine `sel i` and `selSeed i` products into `∏ i, selFactor S i`.
  have hsel_eq : (∏ i : Fin inst.k, if GadgetRel.sel i ∈ S.erase .hub then qMult inst (.sel i) else 1) *
      (∏ i : Fin inst.k, if GadgetRel.selSeed i ∈ S.erase .hub then qMult inst (.selSeed i) else 1) =
      ∏ i : Fin inst.k, selFactor inst S i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold selFactor
    by_cases hs : GadgetRel.sel i ∈ S
    · have hs' : GadgetRel.sel i ∈ S.erase .hub := Finset.mem_erase.mpr ⟨by simp, hs⟩
      by_cases hss : GadgetRel.selSeed i ∈ S
      · have hss' : GadgetRel.selSeed i ∈ S.erase .hub := Finset.mem_erase.mpr ⟨by simp, hss⟩
        simp only [hs, hs', hss, hss', ↓reduceIte, qMult_sel_pair]
      · have hss' : GadgetRel.selSeed i ∉ S.erase .hub := fun h => hss (Finset.mem_of_mem_erase h)
        simp only [hs, hs', hss, hss', ↓reduceIte, mul_one, qMult_sel]
    · have hs' : GadgetRel.sel i ∉ S.erase .hub := fun h => hs (Finset.mem_of_mem_erase h)
      have hss : GadgetRel.selSeed i ∉ S := fun h =>
        hs (treeSubtreeAt_parent_mem hS h (by simp) (v := .selSeed i) (p := .sel i) rfl)
      have hss' : GadgetRel.selSeed i ∉ S.erase .hub := fun h => hss (Finset.mem_of_mem_erase h)
      simp [hs, hs', hss']
  -- Combine `blkA i j` and `blkB i j` products into `∏ i, ∏ j, blkFactor S i j`.
  have hblk_eq : (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
        if GadgetRel.blkA i j ∈ S.erase .hub then qMult inst (.blkA i j) else 1) *
      (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
        if GadgetRel.blkB i j ∈ S.erase .hub then qMult inst (.blkB i j) else 1) =
      ∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold blkFactor
    by_cases ha : GadgetRel.blkA i j ∈ S
    · have ha' : GadgetRel.blkA i j ∈ S.erase .hub := Finset.mem_erase.mpr ⟨by simp, ha⟩
      by_cases hb : GadgetRel.blkB i j ∈ S
      · have hb' : GadgetRel.blkB i j ∈ S.erase .hub := Finset.mem_erase.mpr ⟨by simp, hb⟩
        simp only [ha, ha', hb, hb', ↓reduceIte, qMult_blk_pair]
      · have hb' : GadgetRel.blkB i j ∉ S.erase .hub := fun h => hb (Finset.mem_of_mem_erase h)
        simp only [ha, ha', hb, hb', ↓reduceIte, mul_one, qMult_blkA]
    · have ha' : GadgetRel.blkA i j ∉ S.erase .hub := fun h => ha (Finset.mem_of_mem_erase h)
      have hb : GadgetRel.blkB i j ∉ S := fun h =>
        ha (treeSubtreeAt_parent_mem hS h (by simp) (v := .blkB i j) (p := .blkA i j) rfl)
      have hb' : GadgetRel.blkB i j ∉ S.erase .hub := fun h => hb (Finset.mem_of_mem_erase h)
      simp [ha, ha', hb']
  -- Assemble all factors.
  calc B inst *
        ((if GadgetRel.hubSeed ∈ S.erase .hub then qMult inst .hubSeed else 1) *
          (((∏ i : Fin inst.k, if GadgetRel.sel i ∈ S.erase .hub then qMult inst (.sel i) else 1) *
            (∏ i : Fin inst.k, if GadgetRel.selSeed i ∈ S.erase .hub then qMult inst (.selSeed i) else 1)) *
          ((∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
              if GadgetRel.blkA i j ∈ S.erase .hub then qMult inst (.blkA i j) else 1) *
            (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
              if GadgetRel.blkB i j ∈ S.erase .hub then qMult inst (.blkB i j) else 1))))
      = (B inst * (if GadgetRel.hubSeed ∈ S.erase .hub then qMult inst .hubSeed else 1)) *
          ((∏ i : Fin inst.k, if GadgetRel.sel i ∈ S.erase .hub then qMult inst (.sel i) else 1) *
            (∏ i : Fin inst.k, if GadgetRel.selSeed i ∈ S.erase .hub then qMult inst (.selSeed i) else 1)) *
          ((∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
              if GadgetRel.blkA i j ∈ S.erase .hub then qMult inst (.blkA i j) else 1) *
            (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length,
              if GadgetRel.blkB i j ∈ S.erase .hub then qMult inst (.blkB i j) else 1)) := by ring
    _ = hubSeedFactor inst S *
          (∏ i : Fin inst.k, selFactor inst S i) *
          (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j) := by
        rw [hhs, hsel_eq, hblk_eq]

/-- Product of `blkFactor S i j` is ALWAYS `> 1 / 2` (since unfinished blocks contribute `blkAVal > 1`). -/
theorem prod_blkFactor_gt_half (S : Finset (GadgetRel inst)) :
    (1 : Rat) / 2 < ∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j := by
  have hcomp := prod_complete_blocks_gt_half inst S
  have hle : (∏ i : Fin inst.k, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
      decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) ≤
      ∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j := by
    refine finset_prod_le_prod Finset.univ _ _ (fun i _ => Finset.prod_nonneg fun j _ =>
      by linarith [(blkT_bounds inst i j).1]) (fun i _ => ?_)
    have hrew : (∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) =
        ∏ j : Fin (inst.gaps i).length,
          if GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S then blkT inst i j else 1 := by
      rw [← Finset.prod_filter]
      simp only [decide_eq_true_eq]
    rw [hrew]
    refine finset_prod_le_prod Finset.univ _ _
      (fun j _ => by split_ifs; linarith [(blkT_bounds inst i j).1]; norm_num)
      (fun j _ => ?_)
    unfold blkFactor
    by_cases ha : GadgetRel.blkA i j ∈ S
    · by_cases hb : GadgetRel.blkB i j ∈ S
      · simp [ha, hb]
      · simp only [ha, hb, and_false, ↓reduceIte]
        exact (blkAVal_gt_one inst i j).le
    · simp [ha]
  exact lt_of_lt_of_le hcomp hle

/-- If `(i0, j0)` is an unfinished block in `S`, then `∏ blkFactor > (50 Q - 1) / 2`. -/
theorem prod_blkFactor_ge_of_unfinished (S : Finset (GadgetRel inst))
    (i0 : Fin inst.k) (j0 : Fin (inst.gaps i0).length)
    (ha : .blkA i0 j0 ∈ S) (hb : .blkB i0 j0 ∉ S) :
    (50 * Q inst - 1) / 2 <
      ∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j := by
  have hcomp := prod_complete_blocks_gt_half inst S
  have hle : blkAVal inst i0 j0 *
      (∏ i : Fin inst.k, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) ≤
      ∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst S i j := by
    -- Pull `i0` out of the outer product and `j0` out of the inner product.
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hmul_assoc : blkAVal inst i0 j0 *
        ((∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i0).length =>
            decide (GadgetRel.blkA i0 j ∈ S ∧ GadgetRel.blkB i0 j ∈ S)), blkT inst i0 j) *
          ∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
            decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) =
        (blkAVal inst i0 j0 *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i0).length =>
            decide (GadgetRel.blkA i0 j ∈ S ∧ GadgetRel.blkB i0 j ∈ S)), blkT inst i0 j) *
          ∏ i ∈ Finset.univ.erase i0, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
            decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j := by ring
    rw [hmul_assoc]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
      by linarith [(blkT_bounds inst i j).1]) ?_
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hbf0 : blkFactor inst S i0 j0 = blkAVal inst i0 j0 := by simp [blkFactor, ha, hb]
      rw [hbf0]
      refine mul_le_mul_of_nonneg_left ?_ (blkAVal_pos inst i0 j0).le
      have hj0_not : j0 ∉ Finset.univ.filter (fun j : Fin (inst.gaps i0).length =>
          decide (GadgetRel.blkA i0 j ∈ S ∧ GadgetRel.blkB i0 j ∈ S)) := by simp [hb]
      have hrew : (∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i0).length =>
          decide (GadgetRel.blkA i0 j ∈ S ∧ GadgetRel.blkB i0 j ∈ S)), blkT inst i0 j) =
          ∏ j ∈ Finset.univ.erase j0,
            if GadgetRel.blkA i0 j ∈ S ∧ GadgetRel.blkB i0 j ∈ S then blkT inst i0 j else 1 := by
        rw [← Finset.prod_filter]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => by subst h; exact hb h2, trivial⟩, h1, h2⟩
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      rw [hrew]
      refine finset_prod_le_prod (Finset.univ.erase j0) _ _
        (fun j _ => by split_ifs; linarith [(blkT_bounds inst i0 j).1]; norm_num)
        (fun j _ => ?_)
      unfold blkFactor
      by_cases ha' : GadgetRel.blkA i0 j ∈ S
      · by_cases hb' : GadgetRel.blkB i0 j ∈ S
        · simp [ha', hb']
        · simp only [ha', hb', and_false, ↓reduceIte]; exact (blkAVal_gt_one inst i0 j).le
      · simp [ha']
    · refine finset_prod_le_prod (Finset.univ.erase i0) _ _
        (fun i _ => Finset.prod_nonneg fun j _ => by linarith [(blkT_bounds inst i j).1])
        (fun i _ => ?_)
      have hrew : (∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
          decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) =
          ∏ j : Fin (inst.gaps i).length,
            if GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S then blkT inst i j else 1 := by
        rw [← Finset.prod_filter]
        simp only [decide_eq_true_eq]
      rw [hrew]
      refine finset_prod_le_prod Finset.univ _ _
        (fun j _ => by split_ifs; linarith [(blkT_bounds inst i j).1]; norm_num)
        (fun j _ => ?_)
      unfold blkFactor
      by_cases ha' : GadgetRel.blkA i j ∈ S
      · by_cases hb' : GadgetRel.blkB i j ∈ S
        · simp [ha', hb']
        · simp only [ha', hb', and_false, ↓reduceIte]; exact (blkAVal_gt_one inst i j).le
      · simp [ha']
    · exact Finset.prod_nonneg fun j _ => by
        unfold blkFactor; split_ifs
        · linarith [(blkT_bounds inst i0 j).1]
        · exact (blkAVal_pos inst i0 j).le
        · norm_num
  have haL := (blkAVal_bounds inst i0 j0).1
  have haP := blkAVal_pos inst i0 j0
  have hQ := Q_ge_1000 inst
  have h1 : (50 * Q inst - 1) * (1 / 2) < blkAVal inst i0 j0 *
      (∏ i : Fin inst.k, ∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length =>
        decide (GadgetRel.blkA i j ∈ S ∧ GadgetRel.blkB i j ∈ S)), blkT inst i j) := by
    have hmul := mul_lt_mul_of_pos_left hcomp haP
    nlinarith
  linarith

/-- Every `selFactor S i` is at least `rVal = 1 / 4`. -/
theorem selFactor_ge_rVal (S : Finset (GadgetRel inst)) (i : Fin inst.k) :
    rVal ≤ selFactor inst S i := by
  unfold selFactor
  by_cases hs : GadgetRel.sel i ∈ S
  · by_cases hss : GadgetRel.selSeed i ∈ S
    · simp [hs, hss]
    · simp only [hs, hss, ↓reduceIte]
      have hB := B_ge_100 inst
      have hx := xVal_pos inst
      have hx1 : xVal inst ≤ 1 := by
        have h1 := xVal_le_H inst
        rw [H_eq] at h1
        have hε := eps_le_one_div_1000 inst
        have hε0 := eps_pos inst
        have hn : (1 : Rat) ≤ (inst.numVerts : Rat) + 1 := by
          have : (0 : Rat) ≤ (inst.numVerts : Rat) := Nat.cast_nonneg _; linarith
        have hH1 : (eps inst) ^ 2 / (1000 * ((inst.numVerts : Rat) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        linarith
      have hrx : rVal ≤ rVal / xVal inst := by
        unfold rVal; rw [le_div_iff₀ hx]; linarith
      have hr0 : (0 : Rat) ≤ rVal := by norm_num [rVal]
      have h1 : B inst * rVal ≤ B inst * (rVal / xVal inst) :=
        mul_le_mul_of_nonneg_left hrx (B_pos inst).le
      nlinarith
  · simp only [hs, ↓reduceIte]; norm_num [rVal]

theorem prod_selFactor_ge_r_pow (S : Finset (GadgetRel inst)) :
    rVal ^ inst.k ≤ ∏ i : Fin inst.k, selFactor inst S i := by
  have h := finset_prod_le_prod Finset.univ (fun _ : Fin inst.k => rVal)
    (fun i => selFactor inst S i)
    (fun _ _ => by norm_num [rVal]) (fun i _ => selFactor_ge_rVal inst S i)
  simpa using h

/-! ### 7.3 The four structural prohibitions below cap `2` -/

private theorem subtree_trans {α : Type*} {a b c : JoinTree α}
    (hab : Subtree a b) (hbc : Subtree b c) : Subtree a c := by
  induction hbc with
  | refl => exact hab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

private theorem leafSet_card_pos {α : Type*} [DecidableEq α] (s : JoinTree α) :
    1 ≤ s.leafSet.card := by
  induction s with
  | leaf _ => simp
  | join l r ihl _ =>
      rw [JoinTree.leafSet_join]
      exact le_trans ihl (Finset.card_le_card Finset.subset_union_left)

/-- Claim A: every non-leaf subtree avoiding `{gate1, gate2}` and containing `hub` contains `hubSeed`. -/
theorem hub_nonleaf_contains_hubSeed {t s : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2)
    (hs : Subtree s t) (hnl : ∃ a b, s = .join a b)
    (hhub : .hub ∈ s.leafSet) (hg1 : .gate1 ∉ s.leafSet) (hg2 : .gate2 ∉ s.leafSet) :
    .hubSeed ∈ s.leafSet := by
  have hns := subtree_nodup hs hn
  have hcase : ∀ (u s0 : JoinTree (GadgetRel inst)),
      Subtree s0 s →
      (s0 = .join (.leaf .hub) u ∨ s0 = .join u (.leaf .hub)) →
      .hubSeed ∈ s.leafSet := by
    intro u s0 hs0 heq_s0
    have hsub_t : Subtree s0 t := subtree_trans hs0 hs
    have hns0 := subtree_nodup hsub_t hn
    have hcs0 := subtree_noCrossProducts inst hsub_t hc
    have hcost0 : COut (unscaledProblem inst) s0 < 2 :=
      lt_of_le_of_lt (COut_subtree_le inst hsub_t) hcost
    have hsub_leaf := subtree_leafSet_subset inst hs0
    have hs0_set : s0.leafSet = insert .hub u.leafSet := by
      rcases heq_s0 with rfl | rfl
      · simp [JoinTree.leafSet_join, JoinTree.leafSet_leaf]
      · simp [JoinTree.leafSet_join, JoinTree.leafSet_leaf, Finset.union_comm]
    cases u with
    | leaf w =>
        have hch : ({.hub, w} : Finset (GadgetRel inst)) ∈ cherries t ∨
            ({w, .hub} : Finset (GadgetRel inst)) ∈ cherries t := by
          rcases heq_s0 with rfl | rfl
          · exact Or.inl ((cherries_sublist_of_subtree hsub_t).subset
              (by change _ ∈ ([{GadgetRel.hub, w}] : List (Finset (GadgetRel inst))); simp))
          · exact Or.inr ((cherries_sublist_of_subtree hsub_t).subset
              (by change _ ∈ ([{w, GadgetRel.hub}] : List (Finset (GadgetRel inst))); simp))
        have hseed : IsSeedEdge inst {.hub, w} := by
          rcases hch with h1 | h2
          · exact cherry_isSeedEdge_of_lt_two inst hn hc hcost h1
          · simpa [Finset.pair_comm] using cherry_isSeedEdge_of_lt_two inst hn hc hcost h2
        have hw : w = .hubSeed := by
          rcases hseed with h1 | ⟨i, h2⟩
          · have hmem : GadgetRel.hubSeed ∈ ({.hub, w} : Finset _) := h1 ▸ by simp
            rcases Finset.mem_insert.mp hmem with h | h
            · cases h
            · exact (Finset.mem_singleton.mp h).symm
          · have hmem : GadgetRel.hub ∈ ({.sel i, .selSeed i} : Finset _) := h2 ▸ by simp
            simp at hmem
        subst hw
        exact hsub_leaf (by rw [hs0_set]; simp)
    | join u1 u2 =>
        have hdisj : Disjoint ({.hub} : Finset _) (JoinTree.join u1 u2).leafSet := by
          rcases heq_s0 with rfl | rfl
          · exact children_leafSets_disjoint (.leaf .hub) (.join u1 u2) hns0
          · exact (children_leafSets_disjoint (.join u1 u2) (.leaf .hub) hns0).symm
        have hnoHub : .hub ∉ (JoinTree.join u1 u2).leafSet :=
          Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _)
        have hu_sub_t : Subtree (.join u1 u2) t := by
          rcases heq_s0 with rfl | rfl
          · exact subtree_trans (.right (.refl _)) hsub_t
          · exact subtree_trans (.left (.refl _)) hsub_t
        have hnu := subtree_nodup hu_sub_t hn
        have hcu := subtree_noCrossProducts inst hu_sub_t hc
        obtain ⟨ru, hru⟩ := exists_treeSubtreeAt_of_valid _ (.join u1 u2) hnu hcu
        have hcross_hub : ∃ y ∈ (JoinTree.join u1 u2).leafSet, parent y = some .hub := by
          rcases heq_s0 with rfl | rfl
          · obtain ⟨x, hx, y, hy, hadj⟩ := hcs0.1
            simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hx; subst hx
            rcases hadj with h1 | h2
            · exact ⟨y, hy, h1⟩
            · change parent (GadgetRel.hub (inst := inst)) = some y at h2
              simp [parent] at h2
          · obtain ⟨x, hx, y, hy, hadj⟩ := hcs0.1
            simp only [JoinTree.leafSet_leaf, Finset.mem_singleton] at hy; subst hy
            rcases hadj with h1 | h2
            · change parent (GadgetRel.hub (inst := inst)) = some x at h1
              simp [parent] at h1
            · exact ⟨x, hx, h2⟩
        obtain ⟨y, hy_mem, hy_par⟩ := hcross_hub
        have hy_sel : ∃ i, y = .sel i := by
          cases y with
          | hub => simp [parent] at hy_par
          | gate1 => exact absurd (hsub_leaf (by rw [hs0_set]; exact Finset.mem_insert_of_mem hy_mem)) hg1
          | hubSeed =>
              have hr_eq : ru = .hubSeed :=
                (treeSubtreeAt_root_of_parent_notMem hru hy_mem hy_par hnoHub).symm
              have hu_sub_seed : ∀ v ∈ (JoinTree.join u1 u2).leafSet, v = .hubSeed := by
                intro v hv
                have haux : ∀ d (w : GadgetRel inst), depth w = d →
                    w ∈ (JoinTree.join u1 u2).leafSet → w = .hubSeed := by
                  intro d; induction d using Nat.strong_induction_on with
                  | h d ih =>
                      intro w hdw hwS
                      by_cases hwr : w = .hubSeed
                      · exact hwr
                      · cases hpw : parent w with
                        | none => exact absurd ((parent_eq_none_iff w).mp hpw) (fun h => hnoHub (h ▸ hwS))
                        | some pw =>
                            have hpwS := treeSubtreeAt_parent_mem hru hwS (hr_eq ▸ hwr) hpw
                            have hpw_eq := ih (depth pw) (hdw ▸ depth_parent_lt hpw) pw rfl hpwS
                            subst hpw_eq
                            cases w with
                            | blkA _ j => rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hpw
                            | _ => simp [parent] at hpw
                exact haux (depth v) v rfl hv
              obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hu_sub_t ⟨u1, u2, rfl⟩
              rcases hseed with rfl | ⟨i, rfl⟩
              · exact False.elim (hnoHub (he_sub (by simp)))
              · have := hu_sub_seed (.sel i) (he_sub (by simp)); cases this
          | sel i => exact ⟨i, rfl⟩
          | blkA _ j => rcases j with ⟨_ | j, hj⟩ <;> simp [parent] at hy_par
          | _ => simp [parent] at hy_par
        obtain ⟨i0, rfl⟩ := hy_sel
        have hu_branch : ∀ v ∈ (JoinTree.join u1 u2).leafSet, inSelBranch inst i0 v :=
          subtree_avoiding_hub_sel inst i0 hru hnoHub hy_mem rfl
        obtain ⟨r0, hr0⟩ := exists_treeSubtreeAt_of_valid _ s0 hns0 hcs0
        have hr0_hub : r0 = .hub := treeSubtreeAt_root_eq_of_hub_mem hr0 (by rw [hs0_set]; simp)
        subst hr0_hub
        have hs0_no_g1 : .gate1 ∉ s0.leafSet := fun h => hg1 (hsub_leaf h)
        have hs0_no_g2 : .gate2 ∉ s0.leafSet := fun h => hg2 (hsub_leaf h)
        have hs0_no_hseed : .hubSeed ∉ s0.leafSet := by
          rw [hs0_set]; intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · cases h1
          · exact hu_branch .hubSeed h2
        have hcard_eq := card_hub_support_eq inst hr0 hs0_no_g1 hs0_no_g2
        have hhsf : hubSeedFactor inst s0.leafSet = B inst := by
          simp [hubSeedFactor, hs0_no_hseed]
        have hsf_ge : rVal ≤ ∏ i : Fin inst.k, selFactor inst s0.leafSet i := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          have hother : ∀ i ∈ Finset.univ.erase i0, selFactor inst s0.leafSet i = 1 := by
            intro i hi
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            have hnot : GadgetRel.sel i ∉ s0.leafSet := by
              rw [hs0_set]; intro h
              rcases Finset.mem_insert.mp h with h1 | h2
              · cases h1
              · exact hne (hu_branch (.sel i) h2)
            simp [selFactor, hnot]
          rw [Finset.prod_eq_one hother, mul_one]
          exact selFactor_ge_rVal inst _ i0
        have hbf := prod_blkFactor_gt_half inst s0.leafSet
        have hB := B_ge_100 inst
        have hcard_gt : (2 : Rat) < (unscaledProblem inst).card s0.leafSet := by
          rw [hcard_eq, hhsf]
          have h1 : B inst * rVal ≤ B inst * ∏ i : Fin inst.k, selFactor inst s0.leafSet i :=
            mul_le_mul_of_nonneg_left hsf_ge (B_pos inst).le
          have h2 : (25 : Rat) ≤ B inst * rVal := by unfold rVal; linarith
          have hpos : (0 : Rat) < B inst * ∏ i : Fin inst.k, selFactor inst s0.leafSet i := by linarith
          have h3 := mul_lt_mul_of_pos_left hbf hpos
          linarith
        have hcard_le : (unscaledProblem inst).card s0.leafSet ≤ COut (unscaledProblem inst) s0 := by
          rcases heq_s0 with rfl | rfl
          · rw [COut_join]
            have := COut_nonneg_unscaled inst (.leaf .hub)
            have := COut_nonneg_unscaled inst (.join u1 u2)
            simpa only [JoinTree.leafSet_join] using (by linarith : (unscaledProblem inst).card _ ≤ _)
          · rw [COut_join]
            have := COut_nonneg_unscaled inst (.leaf .hub)
            have := COut_nonneg_unscaled inst (.join u1 u2)
            simpa only [JoinTree.leafSet_join] using (by linarith : (unscaledProblem inst).card _ ≤ _)
        linarith
  obtain ⟨u, hu | hu⟩ := exists_leaf_join_of_nonleaf inst hns hhub hnl
  · exact hcase u (.join (.leaf .hub) u) hu (Or.inl rfl)
  · exact hcase u (.join u (.leaf .hub)) hu (Or.inr rfl)

/-- Claim B: no non-leaf subtree containing `hub` (avoiding `gate1, gate2`) has `sel i` without `selSeed i`. -/
theorem hub_nonleaf_sel_seeded {t s : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2)
    (hs : Subtree s t) (hnl : ∃ a b, s = .join a b)
    (hhub : .hub ∈ s.leafSet) (hg1 : .gate1 ∉ s.leafSet) (hg2 : .gate2 ∉ s.leafSet)
    (i0 : Fin inst.k) (hsel : .sel i0 ∈ s.leafSet) :
    .selSeed i0 ∈ s.leafSet := by
  by_contra hnoSeed
  have hhseed := hub_nonleaf_contains_hubSeed inst hn hc hcost hs hnl hhub hg1 hg2
  have hns := subtree_nodup hs hn
  have hcs := subtree_noCrossProducts inst hs hc
  obtain ⟨rs, hrs⟩ := exists_treeSubtreeAt_of_valid _ s hns hcs
  have hrs_hub : rs = .hub := treeSubtreeAt_root_eq_of_hub_mem hrs hhub
  subst hrs_hub
  have hcard_eq := card_hub_support_eq inst hrs hg1 hg2
  have hhsf : hubSeedFactor inst s.leafSet = H inst := by simp [hubSeedFactor, hhseed]
  have hsf_ge : rVal ^ inst.k * (B inst / xVal inst) ≤ ∏ i : Fin inst.k, selFactor inst s.leafSet i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hsel0 : selFactor inst s.leafSet i0 = B inst * (rVal / xVal inst) := by
      simp [selFactor, hsel, hnoSeed]
    have hrest : rVal ^ (inst.k - 1) ≤ ∏ i ∈ Finset.univ.erase i0, selFactor inst s.leafSet i := by
      have h1 := finset_prod_le_prod (Finset.univ.erase i0) (fun _ => rVal)
        (fun i => selFactor inst s.leafSet i)
        (fun _ _ => by norm_num [rVal]) (fun i _ => selFactor_ge_rVal inst s.leafSet i)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    rw [hsel0]
    have hk1 : inst.k = (inst.k - 1) + 1 := by have := inst.hk; omega
    have hpos : 0 ≤ B inst * (rVal / xVal inst) := by
      have := B_pos inst; have := xVal_pos inst; unfold rVal; positivity
    have hmul := mul_le_mul_of_nonneg_left hrest hpos
    have hrpow : rVal ^ inst.k = rVal * rVal ^ (inst.k - 1) := by
      conv_lhs => rw [hk1, pow_succ]
      ring
    have heq : B inst * (rVal / xVal inst) * rVal ^ (inst.k - 1) =
        rVal ^ inst.k * (B inst / xVal inst) := by
      rw [hrpow]; ring
    linarith
  have hbf := prod_blkFactor_gt_half inst s.leafSet
  have hH_rk : H inst * rVal ^ inst.k = 1 / Q inst := by
    have h1 := Q_mul_H_mul_r_pow inst
    have hQ := (Q_pos inst).ne'
    field_simp [hQ]; linarith
  have hval : H inst * (rVal ^ inst.k * (B inst / xVal inst)) * (1 / 2) = 50 * B inst / eps inst := by
    have h1 : H inst * (rVal ^ inst.k * (B inst / xVal inst)) * (1 / 2) =
        (H inst * rVal ^ inst.k) * (B inst / xVal inst) * (1 / 2) := by ring
    rw [h1, hH_rk]; unfold xVal
    have hQ := (Q_pos inst).ne'
    have hε := (eps_pos inst).ne'
    field_simp [hQ, hε]; ring
  have h50 : (2 : Rat) < 50 * B inst / eps inst := by
    have hε := eps_le_one_div_1000 inst
    have hε0 := eps_pos inst
    have hB := B_ge_100 inst
    rw [lt_div_iff₀ hε0]; nlinarith
  have hcard_gt : (2 : Rat) < (unscaledProblem inst).card s.leafSet := by
    rw [hcard_eq, hhsf]
    have h1 : H inst * (rVal ^ inst.k * (B inst / xVal inst)) ≤
        H inst * ∏ i : Fin inst.k, selFactor inst s.leafSet i :=
      mul_le_mul_of_nonneg_left hsf_ge (H_pos inst).le
    have hpos : 0 < H inst * ∏ i : Fin inst.k, selFactor inst s.leafSet i := by
      have hpos0 : 0 < H inst * (rVal ^ inst.k * (B inst / xVal inst)) := by
        have := H_pos inst; have := B_pos inst; have := xVal_pos inst; unfold rVal; positivity
      linarith
    have h2 := mul_lt_mul_of_pos_left hbf hpos
    linarith
  rcases hnl with ⟨a, b, rfl⟩
  have hcard_le : (unscaledProblem inst).card (JoinTree.join a b).leafSet ≤ COut (unscaledProblem inst) t := by
    have h1 : (unscaledProblem inst).card (JoinTree.join a b).leafSet ≤ COut (unscaledProblem inst) (.join a b) := by
      rw [COut_join]
      have := COut_nonneg_unscaled inst a; have := COut_nonneg_unscaled inst b
      simpa only [JoinTree.leafSet_join] using (by linarith : (unscaledProblem inst).card _ ≤ _)
    exact le_trans h1 (COut_subtree_le inst hs)
  linarith

/-- Claim D: no non-leaf subtree containing `hub` (avoiding `gate1, gate2`) has an unfinished block. -/
theorem hub_nonleaf_no_unfinished_blk {t s : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2)
    (hs : Subtree s t) (hnl : ∃ a b, s = .join a b)
    (hhub : .hub ∈ s.leafSet) (hg1 : .gate1 ∉ s.leafSet) (hg2 : .gate2 ∉ s.leafSet)
    (i0 : Fin inst.k) (j0 : Fin (inst.gaps i0).length) (ha : .blkA i0 j0 ∈ s.leafSet) :
    .blkB i0 j0 ∈ s.leafSet := by
  by_contra hb
  have hhseed := hub_nonleaf_contains_hubSeed inst hn hc hcost hs hnl hhub hg1 hg2
  have hns := subtree_nodup hs hn
  have hcs := subtree_noCrossProducts inst hs hc
  obtain ⟨rs, hrs⟩ := exists_treeSubtreeAt_of_valid _ s hns hcs
  have hrs_hub : rs = .hub := treeSubtreeAt_root_eq_of_hub_mem hrs hhub
  subst hrs_hub
  have hcard_eq := card_hub_support_eq inst hrs hg1 hg2
  have hhsf : hubSeedFactor inst s.leafSet = H inst := by simp [hubSeedFactor, hhseed]
  have hsf := prod_selFactor_ge_r_pow inst s.leafSet
  have hbf := prod_blkFactor_ge_of_unfinished inst s.leafSet i0 j0 ha hb
  have hH_rk : H inst * rVal ^ inst.k = 1 / Q inst := by
    have h1 := Q_mul_H_mul_r_pow inst
    have hQ := (Q_pos inst).ne'
    field_simp [hQ]; linarith
  have hQ := Q_ge_1000 inst
  have hval : (1 / Q inst) * ((50 * Q inst - 1) / 2) > 2 := by
    have hQ0 := Q_pos inst
    rw [one_div, inv_mul_eq_div, gt_iff_lt, lt_div_iff₀ hQ0]
    linarith
  have hcard_gt : (2 : Rat) < (unscaledProblem inst).card s.leafSet := by
    rw [hcard_eq, hhsf]
    have h1 : 1 / Q inst ≤ H inst * ∏ i : Fin inst.k, selFactor inst s.leafSet i := by
      rw [← hH_rk]; exact mul_le_mul_of_nonneg_left hsf (H_pos inst).le
    have hpos : 0 < H inst * ∏ i : Fin inst.k, selFactor inst s.leafSet i := by
      have : 0 < 1 / Q inst := by have := Q_pos inst; positivity
      linarith
    have h2 := mul_lt_mul_of_pos_left hbf hpos
    have h3 : 0 ≤ (50 * Q inst - 1) / 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h1 h3
    linarith
  rcases hnl with ⟨a, b, rfl⟩
  have hcard_le : (unscaledProblem inst).card (JoinTree.join a b).leafSet ≤ COut (unscaledProblem inst) t := by
    have h1 : (unscaledProblem inst).card (JoinTree.join a b).leafSet ≤ COut (unscaledProblem inst) (.join a b) := by
      rw [COut_join]
      have := COut_nonneg_unscaled inst a; have := COut_nonneg_unscaled inst b
      simpa only [JoinTree.leafSet_join] using (by linarith : (unscaledProblem inst).card _ ≤ _)
    exact le_trans h1 (COut_subtree_le inst hs)
  linarith

/-! ### 7.4 Exact cost of a selector prefix subtree via top-down leaf peeling -/

/-- Any valid subtree `b` of a `< 2` plan with exact support `selPrefixSet i p` has exact cost
    `COut b = xVal + alpha * choiceVal i p`. -/
theorem selPrefix_subtree_COut_eq {t : JoinTree (GadgetRel inst)}
    (hn : t.leaves.Nodup) (hc : NoCrossProducts (unscaledProblem inst) t)
    (hcost : COut (unscaledProblem inst) t < 2)
    (i : Fin inst.k) (p : Nat) (hp : p ≤ (inst.gaps i).length)
    (b : JoinTree (GadgetRel inst)) (hb : Subtree b t)
    (hset : b.leafSet = selPrefixSet inst i p) :
    COut (unscaledProblem inst) b = xVal inst + alpha inst * (inst.choiceVal i p : Rat) := by
  induction p generalizing b with
  | zero =>
      have hnb := subtree_nodup hb hn
      have hcb := subtree_noCrossProducts inst hb hc
      have hpair : selPrefixSet inst i 0 = {.sel i, .selSeed i} := by
        ext v; cases v <;> simp [selPrefixSet, inSelPrefix]
      rw [hpair] at hset
      cases b with
      | leaf v =>
          have h1 : GadgetRel.sel i ∈ ({v} : Finset _) := by rw [← JoinTree.leafSet_leaf, hset]; simp
          have h2 : GadgetRel.selSeed i ∈ ({v} : Finset _) := by rw [← JoinTree.leafSet_leaf, hset]; simp
          simp only [Finset.mem_singleton] at h1 h2
          exact absurd (h1.trans h2.symm) (by simp)
      | join bL bR =>
          have hdisj := children_leafSets_disjoint bL bR hnb
          have hcard2 : (JoinTree.join bL bR).leafSet.card = 2 := by rw [hset]; simp
          have hLne : 1 ≤ bL.leafSet.card := leafSet_card_pos bL
          have hRne : 1 ≤ bR.leafSet.card := leafSet_card_pos bR
          rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hdisj] at hcard2
          have hL1 : bL.leafSet.card = 1 := by omega
          have hR1 : bR.leafSet.card = 1 := by omega
          have hL_leaf : ∃ a, bL = .leaf a := by
            cases bL with
            | leaf a => exact ⟨a, rfl⟩
            | join x y =>
                have hnd := (List.nodup_append.mp hnb).1
                have hd := children_leafSets_disjoint x y hnd
                have hx : 1 ≤ x.leafSet.card := leafSet_card_pos x
                have hy : 1 ≤ y.leafSet.card := leafSet_card_pos y
                rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hd] at hL1; omega
          have hR_leaf : ∃ c, bR = .leaf c := by
            cases bR with
            | leaf c => exact ⟨c, rfl⟩
            | join x y =>
                have hnd := (List.nodup_append.mp hnb).2.1
                have hd := children_leafSets_disjoint x y hnd
                have hx : 1 ≤ x.leafSet.card := leafSet_card_pos x
                have hy : 1 ≤ y.leafSet.card := leafSet_card_pos y
                rw [JoinTree.leafSet_join, Finset.card_union_of_disjoint hd] at hR1; omega
          rcases hL_leaf with ⟨a, rfl⟩
          rcases hR_leaf with ⟨c, rfl⟩
          have hunion_ac : (JoinTree.leaf a).leafSet ∪ (JoinTree.leaf c).leafSet =
              {.sel i, .selSeed i} := by
            simpa only [JoinTree.leafSet_join] using hset
          rw [COut_join, COut_leaf, COut_leaf, hunion_ac, card_sel_selSeed]
          simp [MCSumInstance.choiceVal]
  | succ p ih =>
      -- Helper: any subtree `u` of `t` avoiding `.sel i` whose support lies in `selPrefixSet i (p + 1)`
      -- contains no seed edge, hence must be a single `.leaf`.
      have noSeed_isLeaf : ∀ (u : JoinTree (GadgetRel inst)), Subtree u t →
          u.leafSet ⊆ selPrefixSet inst i (p + 1) → .sel i ∉ u.leafSet → ∃ v, u = .leaf v := by
        intro u hu hu_sub hnoSel
        cases u with
        | leaf v => exact ⟨v, rfl⟩
        | join u1 u2 =>
            obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hu ⟨u1, u2, rfl⟩
            rcases hseed with rfl | ⟨i', rfl⟩
            · have : GadgetRel.hub ∈ selPrefixSet inst i (p + 1) := hu_sub (he_sub (by simp))
              simp [selPrefixSet, inSelPrefix] at this
            · have hs_in : GadgetRel.sel i' ∈ selPrefixSet inst i (p + 1) := hu_sub (he_sub (by simp))
              rw [selPrefixSet, Finset.mem_filter] at hs_in
              have hi' : i' = i := by simpa [inSelPrefix] using hs_in.2
              subst i'
              exact absurd (he_sub (by simp)) hnoSel
      -- Helper: for any subtree `s` with `s.leafSet = S` where `S` has size ≥ 2 and `sel i ∈ S`,
      -- the child avoiding `sel i` is `.leaf v` where `v` cannot be the parent of any vertex in `S \ {v}`
      -- and cannot be `selSeed i` if `S.card ≥ 3`.
      let j : Fin (inst.gaps i).length := ⟨p, by omega⟩
      have hB_in : GadgetRel.blkB i j ∈ b.leafSet := by
        rw [hset]; simp [selPrefixSet, inSelPrefix, j]
      have hA_in : GadgetRel.blkA i j ∈ b.leafSet := by
        rw [hset]; simp [selPrefixSet, inSelPrefix, j]
      have hsel_in : GadgetRel.sel i ∈ b.leafSet := by
        rw [hset]; simp [selPrefixSet, inSelPrefix]
      -- Step 1: Peel the top leaf from `b`: it must be `.blkB i j`.
      have hpeelB : ∃ b1 : JoinTree (GadgetRel inst), Subtree b1 t ∧
          b1.leafSet = (selPrefixSet inst i (p + 1)).erase (.blkB i j) ∧
          COut (unscaledProblem inst) b =
            (unscaledProblem inst).card (selPrefixSet inst i (p + 1)) +
            COut (unscaledProblem inst) b1 := by
        cases b with
        | leaf v =>
            have h1 : GadgetRel.sel i ∈ ({v} : Finset _) := hsel_in
            have h2 : GadgetRel.blkB i j ∈ ({v} : Finset _) := hB_in
            simp only [Finset.mem_singleton] at h1 h2
            exact absurd (h1.trans h2.symm) (by simp)
        | join bL bR =>
            have hnb := subtree_nodup hb hn
            have hcb := subtree_noCrossProducts inst hb hc
            have hdisj := children_leafSets_disjoint bL bR hnb
            -- WLOG handle whichever child contains `.sel i`.
            have hsel_split : .sel i ∈ bL.leafSet ∨ .sel i ∈ bR.leafSet := by
              simpa only [JoinTree.leafSet_join, Finset.mem_union] using hsel_in
            have hpeel_side : ∀ (main side : JoinTree (GadgetRel inst)),
                Subtree main t → Subtree side t →
                Disjoint main.leafSet side.leafSet →
                main.leafSet ∪ side.leafSet = selPrefixSet inst i (p + 1) →
                .sel i ∈ main.leafSet →
                ∃ b1 : JoinTree (GadgetRel inst), Subtree b1 t ∧
                  b1.leafSet = (selPrefixSet inst i (p + 1)).erase (.blkB i j) ∧
                  COut (unscaledProblem inst) main + COut (unscaledProblem inst) side =
                    COut (unscaledProblem inst) b1 := by
              intro main side hmain hside hdj hunion hselM
              have hnoSelS : .sel i ∉ side.leafSet := Finset.disjoint_left.mp hdj hselM
              have hside_sub : side.leafSet ⊆ selPrefixSet inst i (p + 1) := by
                rw [← hunion]; exact Finset.subset_union_right
              obtain ⟨v, rfl⟩ := noSeed_isLeaf side hside hside_sub hnoSelS
              have hv_in : v ∈ selPrefixSet inst i (p + 1) := hside_sub (by simp)
              have hmain_eq : main.leafSet = (selPrefixSet inst i (p + 1)).erase v := by
                ext w
                simp only [Finset.mem_erase, ← hunion, Finset.mem_union, JoinTree.leafSet_leaf,
                  Finset.mem_singleton]
                constructor
                · intro hw
                  exact ⟨fun h => Finset.disjoint_left.mp hdj hw (by simp [h]), Or.inl hw⟩
                · rintro ⟨hne, hw | rfl⟩; exact hw; exact absurd rfl hne
              have hnm := subtree_nodup hmain hn
              have hcm := subtree_noCrossProducts inst hmain hc
              obtain ⟨rm, hrm⟩ := exists_treeSubtreeAt_of_valid _ main hnm hcm
              -- `main` has size ≥ 3 (since `selPrefixSet i (p+1)` has size ≥ 4), so `main` is non-leaf and contains `selSeed i`.
              have hmain_nl : ∃ x y, main = .join x y := by
                cases main with
                | leaf w =>
                    have hsel_eq : GadgetRel.sel i = w := by
                      simpa using hselM
                    subst hsel_eq
                    have hA_ne : GadgetRel.blkA i j ≠ .sel i := by simp
                    have hB_ne : GadgetRel.blkB i j ≠ .sel i := by simp
                    have hA_or : GadgetRel.blkA i j = v := by
                      have : GadgetRel.blkA i j ∈ ({.sel i} : Finset _) ∪ {v} := by
                        rw [← JoinTree.leafSet_leaf, ← JoinTree.leafSet_leaf, hunion]
                        simp [selPrefixSet, inSelPrefix, j]
                      simp [hA_ne] at this; exact this
                    have hB_or : GadgetRel.blkB i j = v := by
                      have : GadgetRel.blkB i j ∈ ({.sel i} : Finset _) ∪ {v} := by
                        rw [← JoinTree.leafSet_leaf, ← JoinTree.leafSet_leaf, hunion]
                        simp [selPrefixSet, inSelPrefix, j]
                      simp [hB_ne] at this; exact this
                    exact absurd (hA_or.trans hB_or.symm) (by simp)
                | join x y => exact ⟨x, y, rfl⟩
              have hv_ne_seed : v ≠ .selSeed i := by
                intro heq; subst heq
                obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hmain hmain_nl
                rcases hseed with rfl | ⟨i', rfl⟩
                · have : GadgetRel.hub ∈ selPrefixSet inst i (p + 1) := by
                    rw [← hunion]; exact Finset.mem_union_left _ (he_sub (by simp))
                  simp [selPrefixSet, inSelPrefix] at this
                · have hs_in : GadgetRel.sel i' ∈ selPrefixSet inst i (p + 1) := by
                    rw [← hunion]; exact Finset.mem_union_left _ (he_sub (by simp))
                  rw [selPrefixSet, Finset.mem_filter] at hs_in
                  have hi' : i' = i := by simpa [inSelPrefix] using hs_in.2
                  subst i'
                  have hss_in : GadgetRel.selSeed i ∈ main.leafSet := he_sub (by simp)
                  rw [hmain_eq] at hss_in; simp at hss_in
              have hrm_sel : rm = .sel i := by
                have hnoHub : .hub ∉ main.leafSet := by
                  rw [hmain_eq]; intro h; have := Finset.mem_of_mem_erase h
                  simp [selPrefixSet, inSelPrefix] at this
                exact (treeSubtreeAt_root_of_parent_notMem hrm hselM (v := .sel i) (p := .hub) rfl hnoHub).symm
              subst hrm_sel
              -- `v` must be `.blkB i j` because every other vertex of `selPrefixSet i (p + 1) \ {sel i, selSeed i}`
              -- has a child inside `main.leafSet`, contradicting `TreeSubtreeAt main.leafSet (.sel i)`.
              have hv_eq : v = .blkB i j := by
                simp only [selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
                cases v with
                | sel i' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in; subst i'
                    exact absurd (Finset.mem_singleton_self _) hnoSelS
                | selSeed i' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in; subst i'
                    exact absurd rfl hv_ne_seed
                | blkA i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in
                    rcases hv_in with ⟨hi', hlt⟩; subst i'
                    have hchild_in : GadgetRel.blkB i j' ∈ main.leafSet := by
                      rw [hmain_eq]
                      refine Finset.mem_erase.mpr ⟨by simp, ?_⟩
                      rw [selPrefixSet, Finset.mem_filter]
                      exact ⟨Finset.mem_univ _, by simp [inSelPrefix, hlt]⟩
                    have hpar := treeSubtreeAt_parent_mem hrm hchild_in (by simp)
                      (v := .blkB i j') (p := .blkA i j') rfl
                    rw [hmain_eq] at hpar; simp at hpar
                | blkB i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in
                    rcases hv_in with ⟨hi', hlt⟩; subst i'
                    by_cases hjp : j'.1 = p
                    · exact congrArg (GadgetRel.blkB i) (Fin.ext hjp)
                    · let jnext : Fin (inst.gaps i).length := ⟨j'.1 + 1, by omega⟩
                      have hchild_in : GadgetRel.blkA i jnext ∈ main.leafSet := by
                        rw [hmain_eq]
                        refine Finset.mem_erase.mpr ⟨by simp, ?_⟩
                        rw [selPrefixSet, Finset.mem_filter]
                        refine ⟨Finset.mem_univ _, ?_⟩
                        simp only [inSelPrefix, decide_eq_true_eq, true_and, jnext]
                        omega
                      have hpar := treeSubtreeAt_parent_mem hrm hchild_in (by simp)
                        (v := .blkA i jnext) (p := .blkB i j') rfl
                      rw [hmain_eq] at hpar; simp at hpar
                | _ => simp [inSelPrefix] at hv_in
              subst hv_eq
              exact ⟨main, hmain, hmain_eq, by simp [COut_leaf]⟩
            rcases hsel_split with hL | hR
            · obtain ⟨b1, hb1, hb1_set, hb1_cost⟩ := hpeel_side bL bR
                (subtree_trans (.left (.refl _)) hb) (subtree_trans (.right (.refl _)) hb) hdisj
                (by simpa [JoinTree.leafSet_join] using hset) hL
              refine ⟨b1, hb1, hb1_set, ?_⟩
              rw [COut_join, show bL.leafSet ∪ bR.leafSet = selPrefixSet inst i (p + 1) by
                simpa [JoinTree.leafSet_join] using hset]
              linarith
            · obtain ⟨b1, hb1, hb1_set, hb1_cost⟩ := hpeel_side bR bL
                (subtree_trans (.right (.refl _)) hb) (subtree_trans (.left (.refl _)) hb) hdisj.symm
                (by rw [Finset.union_comm]; simpa [JoinTree.leafSet_join] using hset) hR
              refine ⟨b1, hb1, hb1_set, ?_⟩
              rw [COut_join, show bL.leafSet ∪ bR.leafSet = selPrefixSet inst i (p + 1) by
                simpa [JoinTree.leafSet_join] using hset]
              linarith
      obtain ⟨b1, hb1, hb1_set, hb1_cost⟩ := hpeelB
      -- Step 2: Peel the top leaf from `b1`: it must be `.blkA i j`, leaving `b2` with support `selPrefixSet i p`.
      have hpeelA : ∃ b2 : JoinTree (GadgetRel inst), Subtree b2 t ∧
          b2.leafSet = selPrefixSet inst i p ∧
          COut (unscaledProblem inst) b1 =
            (unscaledProblem inst).card ((selPrefixSet inst i (p + 1)).erase (.blkB i j)) +
            COut (unscaledProblem inst) b2 := by
        have hsel_in1 : GadgetRel.sel i ∈ b1.leafSet := by
          rw [hb1_set]; exact Finset.mem_erase.mpr ⟨by simp, by simp [selPrefixSet, inSelPrefix]⟩
        have hA_in1 : GadgetRel.blkA i j ∈ b1.leafSet := by
          rw [hb1_set]; exact Finset.mem_erase.mpr ⟨by simp, by simp [selPrefixSet, inSelPrefix, j]⟩
        cases b1 with
        | leaf v =>
            have h1 : GadgetRel.sel i ∈ ({v} : Finset _) := hsel_in1
            have h2 : GadgetRel.blkA i j ∈ ({v} : Finset _) := hA_in1
            simp only [Finset.mem_singleton] at h1 h2
            exact absurd (h1.trans h2.symm) (by simp)
        | join bL bR =>
            have hnb1 := subtree_nodup hb1 hn
            have hdisj := children_leafSets_disjoint bL bR hnb1
            have hsel_split : .sel i ∈ bL.leafSet ∨ .sel i ∈ bR.leafSet := by
              simpa only [JoinTree.leafSet_join, Finset.mem_union] using hsel_in1
            have hpeel_side2 : ∀ (main side : JoinTree (GadgetRel inst)),
                Subtree main t → Subtree side t →
                Disjoint main.leafSet side.leafSet →
                main.leafSet ∪ side.leafSet = (selPrefixSet inst i (p + 1)).erase (.blkB i j) →
                .sel i ∈ main.leafSet →
                ∃ b2 : JoinTree (GadgetRel inst), Subtree b2 t ∧
                  b2.leafSet = selPrefixSet inst i p ∧
                  COut (unscaledProblem inst) main + COut (unscaledProblem inst) side =
                    COut (unscaledProblem inst) b2 := by
              intro main side hmain hside hdj hunion hselM
              have hnoSelS : .sel i ∉ side.leafSet := Finset.disjoint_left.mp hdj hselM
              have hside_sub : side.leafSet ⊆ selPrefixSet inst i (p + 1) := by
                intro w hw
                have : w ∈ (selPrefixSet inst i (p + 1)).erase (.blkB i j) := by
                  rw [← hunion]; exact Finset.mem_union_right _ hw
                exact Finset.mem_of_mem_erase this
              obtain ⟨v, rfl⟩ := noSeed_isLeaf side hside hside_sub hnoSelS
              have hv_in1 : v ∈ (selPrefixSet inst i (p + 1)).erase (.blkB i j) := by
                rw [← hunion]; exact Finset.mem_union_right _ (by simp)
              have hv_ne_B : v ≠ .blkB i j := (Finset.mem_erase.mp hv_in1).1
              have hv_in : v ∈ selPrefixSet inst i (p + 1) := Finset.mem_of_mem_erase hv_in1
              have hmain_eq : main.leafSet = ((selPrefixSet inst i (p + 1)).erase (.blkB i j)).erase v := by
                ext w
                simp only [Finset.mem_erase, ← hunion, Finset.mem_union, JoinTree.leafSet_leaf,
                  Finset.mem_singleton]
                constructor
                · intro hw
                  exact ⟨fun h => Finset.disjoint_left.mp hdj hw (by simp [h]), Or.inl hw⟩
                · rintro ⟨hne, hw | rfl⟩; exact hw; exact absurd rfl hne
              have hnm := subtree_nodup hmain hn
              have hcm := subtree_noCrossProducts inst hmain hc
              obtain ⟨rm, hrm⟩ := exists_treeSubtreeAt_of_valid _ main hnm hcm
              -- `main` has size ≥ 2 (since `b1` has size ≥ 3), so `main` is non-leaf and contains `selSeed i`.
              have hmain_nl : ∃ x y, main = .join x y := by
                cases main with
                | leaf w =>
                    have hsel_eq : GadgetRel.sel i = w := by simpa using hselM
                    subst hsel_eq
                    have hss_or : GadgetRel.selSeed i = v := by
                      have : GadgetRel.selSeed i ∈ ({.sel i} : Finset _) ∪ {v} := by
                        rw [← JoinTree.leafSet_leaf, ← JoinTree.leafSet_leaf, hunion]
                        exact Finset.mem_erase.mpr ⟨by simp, by simp [selPrefixSet, inSelPrefix]⟩
                      simp at this; exact this
                    have hA_or : GadgetRel.blkA i j = v := by
                      have : GadgetRel.blkA i j ∈ ({.sel i} : Finset _) ∪ {v} := by
                        rw [← JoinTree.leafSet_leaf, ← JoinTree.leafSet_leaf, hunion]
                        exact Finset.mem_erase.mpr ⟨by simp, by simp [selPrefixSet, inSelPrefix, j]⟩
                      simp at this; exact this
                    exact absurd (hss_or.trans hA_or.symm) (by simp)
                | join x y => exact ⟨x, y, rfl⟩
              have hv_ne_seed : v ≠ .selSeed i := by
                intro heq; subst heq
                obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hmain hmain_nl
                rcases hseed with rfl | ⟨i', rfl⟩
                · have : GadgetRel.hub ∈ selPrefixSet inst i (p + 1) :=
                    Finset.mem_of_mem_erase (by rw [← hunion]; exact Finset.mem_union_left _ (he_sub (by simp)))
                  simp [selPrefixSet, inSelPrefix] at this
                · have hs_in : GadgetRel.sel i' ∈ selPrefixSet inst i (p + 1) :=
                    Finset.mem_of_mem_erase (by rw [← hunion]; exact Finset.mem_union_left _ (he_sub (by simp)))
                  rw [selPrefixSet, Finset.mem_filter] at hs_in
                  have hi' : i' = i := by simpa [inSelPrefix] using hs_in.2
                  subst i'
                  have hss_in : GadgetRel.selSeed i ∈ main.leafSet := he_sub (by simp)
                  rw [hmain_eq] at hss_in; simp at hss_in
              have hrm_sel : rm = .sel i := by
                have hnoHub : .hub ∉ main.leafSet := by
                  rw [hmain_eq]; intro h
                  have := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
                  simp [selPrefixSet, inSelPrefix] at this
                exact (treeSubtreeAt_root_of_parent_notMem hrm hselM (v := .sel i) (p := .hub) rfl hnoHub).symm
              subst hrm_sel
              have hv_eq : v = .blkA i j := by
                simp only [selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
                cases v with
                | sel i' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in; subst i'
                    exact absurd (Finset.mem_singleton_self _) hnoSelS
                | selSeed i' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in; subst i'
                    exact absurd rfl hv_ne_seed
                | blkA i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in
                    rcases hv_in with ⟨hi', hlt⟩; subst i'
                    by_cases hjp : j'.1 = p
                    · exact congrArg (GadgetRel.blkA i) (Fin.ext hjp)
                    · have hneB : GadgetRel.blkB i j' ≠ .blkB i j := fun h => by
                        cases h; exact hjp rfl
                      have hchild_in : GadgetRel.blkB i j' ∈ main.leafSet := by
                        rw [hmain_eq]
                        refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨hneB, ?_⟩⟩
                        rw [selPrefixSet, Finset.mem_filter]
                        exact ⟨Finset.mem_univ _, by simp [inSelPrefix, hlt]⟩
                      have hpar := treeSubtreeAt_parent_mem hrm hchild_in (by simp)
                        (v := .blkB i j') (p := .blkA i j') rfl
                      rw [hmain_eq] at hpar; simp at hpar
                | blkB i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq] at hv_in
                    rcases hv_in with ⟨hi', hlt⟩; subst i'
                    have hjp : j'.1 ≠ p := fun h => hv_ne_B (congrArg (GadgetRel.blkB i) (Fin.ext h))
                    let jnext : Fin (inst.gaps i).length := ⟨j'.1 + 1, by omega⟩
                    have hchild_in : GadgetRel.blkA i jnext ∈ main.leafSet := by
                      rw [hmain_eq]
                      exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr
                        ⟨by simp, by simp [selPrefixSet, inSelPrefix, jnext]; omega⟩⟩
                    have hpar := treeSubtreeAt_parent_mem hrm hchild_in (by simp)
                      (v := .blkA i jnext) (p := .blkB i j') rfl
                    rw [hmain_eq] at hpar; simp at hpar
                | _ => simp [inSelPrefix] at hv_in
              subst hv_eq
              have hmain_p : main.leafSet = selPrefixSet inst i p := by
                rw [hmain_eq]
                ext w
                simp only [Finset.mem_erase, selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
                cases w with
                | blkA i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq, ne_eq, GadgetRel.blkA.injEq,
                      reduceCtorEq, not_false_eq_true, true_and]
                    constructor
                    · rintro ⟨hneA, rfl, hlt⟩
                      refine ⟨rfl, ?_⟩
                      by_contra hge
                      have hEq : j'.1 = p := by omega
                      exact hneA ⟨rfl, heq_of_eq (Fin.ext hEq)⟩
                    · rintro ⟨rfl, hlt⟩
                      refine ⟨?_, rfl, by omega⟩
                      rintro ⟨_, hjeq⟩
                      have : j' = j := eq_of_heq hjeq; subst this; simp [j] at hlt
                | blkB i' j' =>
                    simp only [inSelPrefix, decide_eq_true_eq, ne_eq, GadgetRel.blkB.injEq,
                      reduceCtorEq, not_false_eq_true, true_and]
                    constructor
                    · rintro ⟨hneB, rfl, hlt⟩
                      refine ⟨rfl, ?_⟩
                      by_contra hge
                      have hEq : j'.1 = p := by omega
                      exact hneB ⟨rfl, heq_of_eq (Fin.ext hEq)⟩
                    · rintro ⟨rfl, hlt⟩
                      refine ⟨?_, rfl, by omega⟩
                      rintro ⟨_, hjeq⟩
                      have : j' = j := eq_of_heq hjeq; subst this; simp [j] at hlt
                | _ => simp [inSelPrefix]
              exact ⟨main, hmain, hmain_p, by simp [COut_leaf]⟩
            rcases hsel_split with hL | hR
            · obtain ⟨b2, hb2, hb2_set, hb2_cost⟩ := hpeel_side2 bL bR
                (subtree_trans (.left (.refl _)) hb1) (subtree_trans (.right (.refl _)) hb1) hdisj
                (by simpa [JoinTree.leafSet_join] using hb1_set) hL
              refine ⟨b2, hb2, hb2_set, ?_⟩
              rw [COut_join, show bL.leafSet ∪ bR.leafSet = (selPrefixSet inst i (p + 1)).erase (.blkB i j) by
                simpa [JoinTree.leafSet_join] using hb1_set]
              linarith
            · obtain ⟨b2, hb2, hb2_set, hb2_cost⟩ := hpeel_side2 bR bL
                (subtree_trans (.right (.refl _)) hb1) (subtree_trans (.left (.refl _)) hb1) hdisj.symm
                (by rw [Finset.union_comm]; simpa [JoinTree.leafSet_join] using hb1_set) hR
              refine ⟨b2, hb2, hb2_set, ?_⟩
              rw [COut_join, show bL.leafSet ∪ bR.leafSet = (selPrefixSet inst i (p + 1)).erase (.blkB i j) by
                simpa [JoinTree.leafSet_join] using hb1_set]
              linarith
      obtain ⟨b2, hb2, hb2_set, hb2_cost⟩ := hpeelA
      have hih := ih (by omega) b2 hb2 hb2_set
      -- Evaluate the two peeled cardinalities directly using `selSubtree_spec`.
      have hspec_p := selSubtree_spec inst i p (by omega)
      have hspec_p1 := selSubtree_spec inst i (p + 1) hp
      have hcard_p1 : (unscaledProblem inst).card (selPrefixSet inst i (p + 1)) =
          xVal inst * prefixProd inst i p * blkT inst i j := by
        rw [← hspec_p1.1, hspec_p1.2.2.2.2.1, prefixProd_succ inst i p (by omega)]; ring
      have hcard_pA : (unscaledProblem inst).card ((selPrefixSet inst i (p + 1)).erase (.blkB i j)) =
          xVal inst * prefixProd inst i p * blkAVal inst i j := by
        have herase_eq : (selPrefixSet inst i (p + 1)).erase (.blkB i j) =
            insert (.blkA i j) (selPrefixSet inst i p) := by
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert, selPrefixSet, Finset.mem_filter,
            Finset.mem_univ, true_and]
          cases w with
          | blkA i' j' =>
              simp only [inSelPrefix, decide_eq_true_eq, ne_eq, reduceCtorEq, not_false_eq_true,
                true_and, GadgetRel.blkA.injEq]
              constructor
              · rintro ⟨rfl, hlt⟩
                by_cases hEq : j'.1 = p
                · left; exact ⟨rfl, heq_of_eq (Fin.ext hEq)⟩
                · right; exact ⟨rfl, by omega⟩
              · rintro (⟨rfl, hjeq⟩ | ⟨rfl, hlt⟩)
                · have : j' = j := eq_of_heq hjeq; subst this; exact ⟨rfl, by simp [j]⟩
                · exact ⟨rfl, by omega⟩
          | blkB i' j' =>
              simp only [inSelPrefix, decide_eq_true_eq, ne_eq, GadgetRel.blkB.injEq,
                reduceCtorEq, false_or]
              constructor
              · rintro ⟨hne, rfl, hlt⟩
                refine ⟨rfl, ?_⟩
                by_contra hge
                have hEq : j'.1 = p := by omega
                exact hne ⟨rfl, heq_of_eq (Fin.ext hEq)⟩
              · rintro ⟨rfl, hlt⟩
                refine ⟨?_, rfl, by omega⟩
                rintro ⟨_, hjeq⟩; have : j' = j := eq_of_heq hjeq; subst this; simp [j] at hlt
          | _ => simp [inSelPrefix]
        rw [herase_eq]
        have htree_p : TreeSubtreeAt (selPrefixSet inst i p) (.sel i) := by
          rw [← hspec_p.1]; exact hspec_p.2.2.2.1
        have hA_not_p : GadgetRel.blkA i j ∉ selPrefixSet inst i p := by
          simp [selPrefixSet, inSelPrefix, j]
        have hparA : ∃ pa ∈ selPrefixSet inst i p, parent (.blkA i j) = some pa := by
          cases p with
          | zero => exact ⟨.sel i, by simp [selPrefixSet, inSelPrefix], rfl⟩
          | succ q => exact ⟨.blkB i ⟨q, by omega⟩, by simp [selPrefixSet, inSelPrefix], rfl⟩
        obtain ⟨pa, hpa_mem, hpa_eq⟩ := hparA
        have hstep := card_insert_child inst htree_p hA_not_p hpa_eq hpa_mem
        rw [hstep.2, ← hspec_p.1, hspec_p.2.2.2.2.1, qMult_blkA]
      rw [hb1_cost, hb2_cost, hcard_p1, hcard_pA, hih, choiceVal_succ inst i p (by omega)]
      push_cast
      have hid := blk_charge_identity inst i j
      linarith

/-! ### 7.5 Main Soundness Theorem and Scaled Reduction Equivalence (Theorem 3.1) -/

/-- Soundness (unscaled): any valid full plan with `COut < capU` certifies a `k-MC-SUM` solution. -/
theorem soundness_unscaled {t : JoinTree (GadgetRel inst)}
    (hval : IsValidPlan (unscaledProblem inst) t)
    (hcostU : COut (unscaledProblem inst) t < capU inst) :
    inst.HasSolution := by
  have hn : t.leaves.Nodup := hval.1.1
  have hfull : t.leafSet = Finset.univ := hval.1.2
  have hc : NoCrossProducts (unscaledProblem inst) t := hval.2
  have hcost : COut (unscaledProblem inst) t < 2 := lt_trans hcostU (capU_lt_two inst)
  have htr : ∀ {a b c : JoinTree (GadgetRel inst)}, Subtree a b → Subtree b c → Subtree a c := by
    intro a b c hab hbc; induction hbc with
    | refl => exact hab
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
  -- Step 1: Locate the unique internal split separating `hub` and `gate1`.
  obtain ⟨l0, r0, hsub_g1, hsep_g1⟩ := exists_split_node inst hn (by simp : GadgetRel.hub ≠ .gate1)
    (by rw [hfull]; exact Finset.mem_univ _) (by rw [hfull]; exact Finset.mem_univ _)
  have hgate_extract : ∀ (hubSide gateSide : JoinTree (GadgetRel inst)),
      Subtree (.join hubSide gateSide) t ∨ Subtree (.join gateSide hubSide) t →
      .hub ∈ hubSide.leafSet → .gate1 ∈ gateSide.leafSet →
      gateSide = .leaf .gate1 ∧
      Subtree hubSide t ∧
      .gate1 ∉ hubSide.leafSet ∧ .gate2 ∉ hubSide.leafSet ∧
      COut (unscaledProblem inst) hubSide +
        (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) ≤ COut (unscaledProblem inst) t := by
    intro hubSide gateSide hsub_join hhub_in hg1_in
    have hsub_t : Subtree (.join hubSide gateSide) t ∨ Subtree (.join gateSide hubSide) t := hsub_join
    have hdisj : Disjoint hubSide.leafSet gateSide.leafSet := by
      rcases hsub_t with h1 | h2
      · exact children_leafSets_disjoint hubSide gateSide (subtree_nodup h1 hn)
      · exact (children_leafSets_disjoint gateSide hubSide (subtree_nodup h2 hn)).symm
    have hsubH : Subtree hubSide t := by
      rcases hsub_t with h1 | h2; exact htr (.left (.refl _)) h1; exact htr (.right (.refl _)) h2
    have hsubG : Subtree gateSide t := by
      rcases hsub_t with h1 | h2; exact htr (.right (.refl _)) h1; exact htr (.left (.refl _)) h2
    have hnoHubG : .hub ∉ gateSide.leafSet := Finset.disjoint_left.mp hdisj hhub_in
    obtain ⟨rG, hrG⟩ := exists_treeSubtreeAt_of_valid _ gateSide (subtree_nodup hsubG hn)
      (subtree_noCrossProducts inst hsubG hc)
    have hG_gate : ∀ v ∈ gateSide.leafSet, inGateBranch inst v :=
      subtree_avoiding_hub_gate inst hrG hnoHubG hg1_in trivial
    have hG_leaf : gateSide = .leaf .gate1 := by
      cases gateSide with
      | leaf v =>
          have hv : .gate1 = v := by simpa using hg1_in
          subst hv; rfl
      | join a b =>
          obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hsubG ⟨a, b, rfl⟩
          rcases hseed with rfl | ⟨i, rfl⟩
          · exact False.elim (hG_gate .hub (he_sub (by simp)))
          · exact False.elim (hG_gate (.sel i) (he_sub (by simp)))
    have hg1_notH : .gate1 ∉ hubSide.leafSet := Finset.disjoint_right.mp hdisj hg1_in
    obtain ⟨rH, hrH⟩ := exists_treeSubtreeAt_of_valid _ hubSide (subtree_nodup hsubH hn)
      (subtree_noCrossProducts inst hsubH hc)
    have hrH_hub : rH = .hub := treeSubtreeAt_root_eq_of_hub_mem hrH hhub_in
    subst hrH_hub
    have hg2_notH : .gate2 ∉ hubSide.leafSet := fun h =>
      hg1_notH (treeSubtreeAt_parent_mem hrH h (by simp) (v := .gate2) (p := .gate1) rfl)
    have hcost_le : COut (unscaledProblem inst) hubSide +
        (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) ≤ COut (unscaledProblem inst) t := by
      rcases hsub_t with h1 | h2
      · have hc1 := COut_subtree_le inst h1
        rw [hG_leaf, COut_join, COut_leaf, JoinTree.leafSet_leaf, Finset.union_singleton] at hc1
        linarith
      · have hc2 := COut_subtree_le inst h2
        rw [hG_leaf, COut_join, COut_leaf, JoinTree.leafSet_leaf, Finset.singleton_union] at hc2
        linarith
    exact ⟨hG_leaf, hsubH, hg1_notH, hg2_notH, hcost_le⟩
  obtain ⟨hubSide, hsubH, hhub_inH, hg1_notH, hg2_notH, hcost_gate⟩ :
      ∃ hubSide : JoinTree (GadgetRel inst), Subtree hubSide t ∧
        .hub ∈ hubSide.leafSet ∧ .gate1 ∉ hubSide.leafSet ∧ .gate2 ∉ hubSide.leafSet ∧
        COut (unscaledProblem inst) hubSide +
          (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) ≤ COut (unscaledProblem inst) t := by
    rcases hsep_g1 with ⟨hh, hg⟩ | ⟨hh, hg⟩
    · obtain ⟨_, h1, h2, h3, h4⟩ := hgate_extract l0 r0 (Or.inl hsub_g1) hh hg
      exact ⟨l0, h1, hh, h2, h3, h4⟩
    · obtain ⟨_, h1, h2, h3, h4⟩ := hgate_extract r0 l0 (Or.inr hsub_g1) hh hg
      exact ⟨r0, h1, hh, h2, h3, h4⟩
  have hcard_gate_lt2 : (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) < 2 := by
    have := COut_nonneg_unscaled inst hubSide; linarith
  have hnH := subtree_nodup hsubH hn
  have hcH := subtree_noCrossProducts inst hsubH hc
  obtain ⟨rH, hrH⟩ := exists_treeSubtreeAt_of_valid _ hubSide hnH hcH
  have hrH_hub : rH = .hub := treeSubtreeAt_root_eq_of_hub_mem hrH hhub_inH
  subst hrH_hub
  -- `hubSide` is a non-leaf (if it were `.leaf .hub`, joining `gate1` would cost `B * Q ≥ 100 > 2`).
  have hH_nl : ∃ a b, hubSide = .join a b := by
    cases hubSide with
    | leaf v =>
        have hv : GadgetRel.hub = v := by simpa using hhub_inH
        subst hv
        have hns_g1 : ¬ IsSeedEdge inst {.gate1, .hub} := by
          rintro (h | ⟨i, h⟩)
          · have hmem : GadgetRel.gate1 ∈ ({.hub, .hubSeed} : Finset (GadgetRel inst)) :=
              h ▸ Finset.mem_insert_self GadgetRel.gate1 {GadgetRel.hub}
            simp at hmem
          · have hmem : GadgetRel.gate1 ∈ ({.sel i, .selSeed i} : Finset (GadgetRel inst)) :=
              h ▸ Finset.mem_insert_self GadgetRel.gate1 {GadgetRel.hub}
            simp at hmem
        have hgt := card_nonseed_edge_gt_two inst (v := .gate1) (p := .hub) rfl hns_g1
        have hpair_g1 : insert (GadgetRel.gate1 (inst := inst))
            (JoinTree.leaf (GadgetRel.hub (inst := inst))).leafSet =
            {GadgetRel.gate1, GadgetRel.hub} := by ext w; simp
        rw [hpair_g1] at hcard_gate_lt2
        linarith
    | join a b => exact ⟨a, b, rfl⟩
  -- Apply Claims A, B, D to `hubSide`.
  have hhseedH := hub_nonleaf_contains_hubSeed inst hn hc hcost hsubH hH_nl hhub_inH hg1_notH hg2_notH
  have hseededH := fun i hsel =>
    hub_nonleaf_sel_seeded inst hn hc hcost hsubH hH_nl hhub_inH hg1_notH hg2_notH i hsel
  have hnoUnfH := fun i j ha =>
    hub_nonleaf_no_unfinished_blk inst hn hc hcost hsubH hH_nl hhub_inH hg1_notH hg2_notH i j ha
  -- Step 2 (Claim C): All `k` selectors must belong to `hubSide.leafSet`.
  have hallSel : ∀ i : Fin inst.k, .sel i ∈ hubSide.leafSet := by
    intro i0
    by_contra hnotSel
    have hstep := card_insert_child inst hrH hg1_notH (v := .gate1) (p := .hub) rfl hhub_inH
    have hcard_H := card_hub_support_eq inst hrH hg1_notH hg2_notH
    have hhsf : hubSeedFactor inst hubSide.leafSet = H inst := by simp [hubSeedFactor, hhseedH]
    have hsf_ge : rVal ^ (inst.k - 1) ≤ ∏ i : Fin inst.k, selFactor inst hubSide.leafSet i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hs0 : selFactor inst hubSide.leafSet i0 = 1 := by simp [selFactor, hnotSel]
      rw [hs0, one_mul]
      have h1 := finset_prod_le_prod (Finset.univ.erase i0) (fun _ => rVal)
        (fun i => selFactor inst hubSide.leafSet i)
        (fun _ _ => by norm_num [rVal]) (fun i _ => selFactor_ge_rVal inst hubSide.leafSet i)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hbf := prod_blkFactor_gt_half inst hubSide.leafSet
    have hQHr : Q inst * H inst * rVal ^ (inst.k - 1) = 4 := by
      have hk1 : inst.k = (inst.k - 1) + 1 := by have := inst.hk; omega
      have h1 := Q_mul_H_mul_r_pow inst
      conv_lhs at h1 => rw [hk1, pow_succ]
      unfold rVal at h1 ⊢
      linarith
    have hgt2 : (2 : Rat) < (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) := by
      rw [hstep.2, hcard_H, hhsf, qMult_gate1]
      have h1 : 4 ≤ Q inst * (H inst * ∏ i : Fin inst.k, selFactor inst hubSide.leafSet i) := by
        have h1a := mul_le_mul_of_nonneg_left hsf_ge (mul_nonneg (Q_pos inst).le (H_pos inst).le)
        linarith
      have hpos : 0 < H inst * (∏ i : Fin inst.k, selFactor inst hubSide.leafSet i) * Q inst := by linarith
      have h2 := mul_lt_mul_of_pos_left hbf hpos
      have hrew : H inst * (∏ i : Fin inst.k, selFactor inst hubSide.leafSet i) *
          (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst hubSide.leafSet i j) * Q inst =
          (H inst * (∏ i : Fin inst.k, selFactor inst hubSide.leafSet i) * Q inst) *
          (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst hubSide.leafSet i j) := by ring
      rw [hrew]; linarith
    linarith
  -- Step 3: Extract exact choice vector `choice i` from `hubSide.leafSet`.
  let choice : Fin inst.k → Nat := fun i =>
    (Finset.univ.filter fun j : Fin (inst.gaps i).length =>
      decide (GadgetRel.blkA i j ∈ hubSide.leafSet)).card
  have hchoice_le : ∀ i, choice i ≤ (inst.gaps i).length := by
    intro i
    calc choice i ≤ (Finset.univ : Finset (Fin (inst.gaps i).length)).card := Finset.card_filter_le _ _
      _ = (inst.gaps i).length := Fintype.card_fin _
  -- Downward closure of `{j | blkA i j ∈ hubSide.leafSet}`: it equals `{j | j.1 < choice i}`.
  have hblkA_down : ∀ i (j₁ j₂ : Fin (inst.gaps i).length), j₁.1 ≤ j₂.1 →
      .blkA i j₂ ∈ hubSide.leafSet → .blkA i j₁ ∈ hubSide.leafSet := by
    intro i j₁ j₂ hle h2
    have hstep_dec : ∀ m (hm : m + 1 < (inst.gaps i).length),
        .blkA i ⟨m + 1, hm⟩ ∈ hubSide.leafSet → .blkA i ⟨m, by omega⟩ ∈ hubSide.leafSet := by
      intro m hm hA
      have hB := treeSubtreeAt_parent_mem hrH hA (by simp)
        (v := .blkA i ⟨m + 1, hm⟩) (p := .blkB i ⟨m, by omega⟩) rfl
      exact treeSubtreeAt_parent_mem hrH hB (by simp)
        (v := .blkB i ⟨m, by omega⟩) (p := .blkA i ⟨m, by omega⟩) rfl
    have haux : ∀ d (a b : Fin (inst.gaps i).length), b.1 - a.1 = d → a.1 ≤ b.1 →
        .blkA i b ∈ hubSide.leafSet → .blkA i a ∈ hubSide.leafSet := by
      intro d; induction d with
      | zero =>
          intro a b hd hle' hb
          have : a = b := Fin.ext (by omega)
          rwa [this]
      | succ d ih =>
          intro a b hd hle' hb
          have hb1 : b.1 = (b.1 - 1) + 1 := by omega
          have hb_lt : b.1 < (inst.gaps i).length := b.2
          have hprev : .blkA i ⟨b.1 - 1, by omega⟩ ∈ hubSide.leafSet :=
            hstep_dec (b.1 - 1) (by omega) (by convert hb using 2; exact Fin.ext hb1.symm)
          exact ih a ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hprev
    exact haux (j₂.1 - j₁.1) j₁ j₂ rfl hle h2
  have hblkA_iff : ∀ i (j : Fin (inst.gaps i).length),
      .blkA i j ∈ hubSide.leafSet ↔ j.1 < choice i := by
    intro i j
    let F := Finset.univ.filter fun m : Fin (inst.gaps i).length =>
      decide (GadgetRel.blkA i m ∈ hubSide.leafSet)
    have hF_eq : F = Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card) := by
      -- Standard downward-closed Fin subset equals `{m | m.1 < F.card}`.
      by_contra hne
      have hnot_sub : ¬ (∀ m : Fin (inst.gaps i).length, m ∈ F → m.1 < F.card) := by
        intro hall_lt
        apply hne
        have hsub : F ⊆ Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card) := by
          intro m hm; simp [hall_lt m hm]
        have hcard_rhs : (Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card)).card = F.card := by
          have hle_len : F.card ≤ (inst.gaps i).length := hchoice_le i
          let emb : Fin F.card ↪ Fin (inst.gaps i).length :=
            ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have himg : (Finset.univ.map emb) =
              Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card) := by
            ext m; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
              decide_eq_true_eq, emb, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨x, rfl⟩; exact x.2
            · intro hlt; exact ⟨⟨m.1, hlt⟩, rfl⟩
          rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      push_neg at hnot_sub
      obtain ⟨m₀, hm₀, hge⟩ := hnot_sub
      have hm₀A : GadgetRel.blkA i m₀ ∈ hubSide.leafSet := by
        simpa [F] using hm₀
      have hsub2 : (Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 ≤ m₀.1)) ⊆ F := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hblkA_down i m m₀ hm hm₀A
      have hcard_le2 := Finset.card_le_card hsub2
      have hcard_lhs : (Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 ≤ m₀.1)).card = m₀.1 + 1 := by
        have hm0_lt : m₀.1 < (inst.gaps i).length := m₀.2
        let emb : Fin (m₀.1 + 1) ↪ Fin (inst.gaps i).length :=
          ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have himg : (Finset.univ.map emb) =
            Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 ≤ m₀.1) := by
          ext m; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
            decide_eq_true_eq, emb, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, rfl⟩; exact Nat.le_of_lt_succ x.2
          · intro hle'; exact ⟨⟨m.1, by omega⟩, rfl⟩
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    have hmem : j ∈ F ↔ j ∈ Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card) := by
      conv_lhs => rw [hF_eq]
    have hL : j ∈ F ↔ GadgetRel.blkA i j ∈ hubSide.leafSet := by simp [F]
    have hR : (j ∈ Finset.univ.filter fun m : Fin (inst.gaps i).length => decide (m.1 < F.card)) ↔
        j.1 < choice i := by simp [choice, F]
    exact hL.symm.trans (hmem.trans hR)
  -- Exact evaluation of `card (insert gate1 hubSide.leafSet) = totalPrefixProd choice`.
  have hcard_gate_eq : (unscaledProblem inst).card (insert .gate1 hubSide.leafSet) =
      totalPrefixProd inst choice := by
    have hstep := card_insert_child inst hrH hg1_notH (v := .gate1) (p := .hub) rfl hhub_inH
    have hcard_H := card_hub_support_eq inst hrH hg1_notH hg2_notH
    have hhsf : hubSeedFactor inst hubSide.leafSet = H inst := by simp [hubSeedFactor, hhseedH]
    have hsf_eq : (∏ i : Fin inst.k, selFactor inst hubSide.leafSet i) = rVal ^ inst.k := by
      have : ∀ i ∈ (Finset.univ : Finset (Fin inst.k)), selFactor inst hubSide.leafSet i = rVal := by
        intro i _
        simp [selFactor, hallSel i, hseededH i (hallSel i)]
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbf_eq : (∏ i : Fin inst.k, ∏ j : Fin (inst.gaps i).length, blkFactor inst hubSide.leafSet i j) =
        totalPrefixProd inst choice := by
      unfold totalPrefixProd
      refine Finset.prod_congr rfl fun i _ => ?_
      have hterm : ∀ j : Fin (inst.gaps i).length,
          blkFactor inst hubSide.leafSet i j = if j.1 < choice i then blkT inst i j else 1 := by
        intro j
        unfold blkFactor
        by_cases hlt : j.1 < choice i
        · have ha := (hblkA_iff i j).mpr hlt
          have hb := hnoUnfH i j ha
          simp [ha, hb, hlt]
        · have hna : GadgetRel.blkA i j ∉ hubSide.leafSet := fun h => hlt ((hblkA_iff i j).mp h)
          simp [hna, hlt]
      simp_rw [hterm]
      rw [← Finset.prod_filter]
      -- Show `∏_{j < p} blkT i j = prefixProd inst i p` by induction on `p ≤ length`.
      have hprod_p : ∀ p (hp : p ≤ (inst.gaps i).length),
          (∏ j ∈ Finset.univ.filter (fun j : Fin (inst.gaps i).length => j.1 < p), blkT inst i j) =
          prefixProd inst i p := by
        intro p
        induction p with
        | zero =>
            intro _
            have : Finset.univ.filter (fun j : Fin (inst.gaps i).length => j.1 < 0) = ∅ := by ext j; simp
            simp [this, prefixProd]
        | succ p ihp =>
            intro hp
            let j0 : Fin (inst.gaps i).length := ⟨p, by omega⟩
            have hins : Finset.univ.filter (fun j : Fin (inst.gaps i).length => j.1 < p + 1) =
                insert j0 (Finset.univ.filter (fun j : Fin (inst.gaps i).length => j.1 < p)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                j0, Fin.ext_iff]; omega
            have hj0_not : j0 ∉ Finset.univ.filter (fun j : Fin (inst.gaps i).length => j.1 < p) := by
              simp [j0]
            rw [hins, Finset.prod_insert hj0_not, ihp (by omega), prefixProd_succ inst i p (by omega),
              mul_comm]
      exact hprod_p (choice i) (hchoice_le i)
    rw [hstep.2, hcard_H, hhsf, hsf_eq, hbf_eq, qMult_gate1]
    have hqhr := Q_mul_H_mul_r_pow inst
    calc H inst * rVal ^ inst.k * totalPrefixProd inst choice * Q inst
        = (Q inst * H inst * rVal ^ inst.k) * totalPrefixProd inst choice := by ring
      _ = 1 * totalPrefixProd inst choice := by rw [hqhr]
      _ = totalPrefixProd inst choice := one_mul _
  -- Step 4: For each selector `i`, find its pre-merge subtree `b_i` inside `hubSide` and prove
  -- `b_i.leafSet = selPrefixSet inst i (choice i)`.
  have hex_selSub : ∀ i : Fin inst.k, ∃ bi : JoinTree (GadgetRel inst),
      Subtree bi hubSide ∧ bi.leafSet = selPrefixSet inst i (choice i) := by
    intro i
    obtain ⟨a0, b0, hsub_i, hsep_i⟩ := exists_split_node inst hnH (by simp : GadgetRel.hub ≠ .sel i)
      hhub_inH (hallSel i)
    have hextract : ∀ (hSide sSide : JoinTree (GadgetRel inst)),
        Subtree (.join hSide sSide) hubSide ∨ Subtree (.join sSide hSide) hubSide →
        .hub ∈ hSide.leafSet → .sel i ∈ sSide.leafSet →
        Subtree sSide hubSide ∧ sSide.leafSet = selPrefixSet inst i (choice i) := by
      intro hSide sSide hjoin_sub hh_in hs_in
      have hdisj : Disjoint hSide.leafSet sSide.leafSet := by
        rcases hjoin_sub with h1 | h2
        · exact children_leafSets_disjoint hSide sSide (subtree_nodup h1 hnH)
        · exact (children_leafSets_disjoint sSide hSide (subtree_nodup h2 hnH)).symm
      have hsubS_H : Subtree sSide hubSide := by
        rcases hjoin_sub with h1 | h2
        · exact htr (.right (.refl _)) h1
        · exact htr (.left (.refl _)) h2
      have hsubS_t : Subtree sSide t := htr hsubS_H hsubH
      have hnoHubS : .hub ∉ sSide.leafSet := Finset.disjoint_left.mp hdisj hh_in
      obtain ⟨rS, hrS⟩ := exists_treeSubtreeAt_of_valid _ sSide (subtree_nodup hsubS_t hn)
        (subtree_noCrossProducts inst hsubS_t hc)
      have hS_branch : ∀ v ∈ sSide.leafSet, inSelBranch inst i v :=
        subtree_avoiding_hub_sel inst i hrS hnoHubS hs_in rfl
      -- `selSeed i ∈ sSide.leafSet` (cannot be in `hSide` because `sel i ∉ hSide`, and `J_i` contains `hub` and `sel i`, so Claim B puts `selSeed i ∈ J_i`).
      have hss_inS : .selSeed i ∈ sSide.leafSet := by
        have hss_J : .selSeed i ∈ hSide.leafSet ∪ sSide.leafSet := by
          rcases hjoin_sub with hJ1 | hJ2
          · have := hub_nonleaf_sel_seeded inst hn hc hcost (htr hJ1 hsubH) ⟨_, _, rfl⟩
              (by simp [hh_in]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ1 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ1 h)) i (by simp [hs_in])
            simpa [JoinTree.leafSet_join] using this
          · have := hub_nonleaf_sel_seeded inst hn hc hcost (htr hJ2 hsubH) ⟨_, _, rfl⟩
              (by simp [hh_in]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ2 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ2 h)) i (by simp [hs_in])
            simpa [JoinTree.leafSet_join, Finset.union_comm] using this
        rcases Finset.mem_union.mp hss_J with h1 | h2
        · have hsub_h_t : Subtree hSide t := by
            rcases hjoin_sub with h' | h'
            · exact htr (htr (.left (.refl _)) h') hsubH
            · exact htr (htr (.right (.refl _)) h') hsubH
          obtain ⟨rh, hrh⟩ := exists_treeSubtreeAt_of_valid _ hSide
            (subtree_nodup hsub_h_t hn) (subtree_noCrossProducts inst hsub_h_t hc)
          have hsel_inH' := treeSubtreeAt_parent_mem hrh h1
            (by rw [treeSubtreeAt_root_eq_of_hub_mem hrh hh_in]; simp)
            (v := .selSeed i) (p := .sel i) rfl
          exact absurd hsel_inH' (Finset.disjoint_right.mp hdisj hs_in)
        · exact h2
      -- Every `blkA i j` with `j.1 < choice i` MUST belong to `sSide.leafSet`!
      have hA_inS : ∀ j : Fin (inst.gaps i).length, j.1 < choice i → .blkA i j ∈ sSide.leafSet := by
        intro j hj
        by_contra hA_notS
        have hA_inH : .blkA i j ∈ hubSide.leafSet := (hblkA_iff i j).mpr hj
        -- Split `hubSide` between `hub` and `blkA i j`.
        obtain ⟨u0, v0, hsub_A, hsep_A⟩ := exists_split_node inst hnH
          (by simp : GadgetRel.hub ≠ .blkA i j) hhub_inH hA_inH
        -- Helper: for the split node separating `hub` and `blkA i j`, the `blkA i j`-side avoids `hub`
        -- AND cannot contain `sel i` (otherwise `sel i` and `blkA i j` would lie in a subtree disjoint from `hub`,
        -- forcing it to contain `sSide` or vice versa, contradicting `sSide` being the split of `hub` and `sel i`).
        have hbad : ∀ (hA sA : JoinTree (GadgetRel inst)),
            Subtree (.join hA sA) hubSide ∨ Subtree (.join sA hA) hubSide →
            .hub ∈ hA.leafSet → .blkA i j ∈ sA.leafSet → False := by
          intro hA sA hjoinA hhA hAsA
          have hdisjA : Disjoint hA.leafSet sA.leafSet := by
            rcases hjoinA with h1 | h2
            · exact children_leafSets_disjoint hA sA (subtree_nodup h1 hnH)
            · exact (children_leafSets_disjoint sA hA (subtree_nodup h2 hnH)).symm
          have hsub_sA_H : Subtree sA hubSide := by
            rcases hjoinA with h1 | h2; exact htr (.right (.refl _)) h1; exact htr (.left (.refl _)) h2
          have hsub_sA_t : Subtree sA t := htr hsub_sA_H hsubH
          have hnoHub_sA : .hub ∉ sA.leafSet := Finset.disjoint_left.mp hdisjA hhA
          -- `sel i ∉ sA.leafSet`! Because `sA` and `sSide` are both subtrees of `hubSide` avoiding `hub`:
          -- if `sel i ∈ sA.leafSet`, then since `sA` and `sSide` share `sel i` and `blkA i j ∈ sA \ sSide`,
          -- `sSide` is a proper subtree of `sA`, forcing `J_i` (which contains `hub`) to lie inside `sA`, contradicting `hub ∉ sA`!
          have hnoSel_sA : .sel i ∉ sA.leafSet := by
            intro hsel_sA
            rcases subtree_nested_or_disjoint inst hnH hsub_sA_H hsubS_H with h1 | h2 | h3
            · exact hA_notS (subtree_leafSet_subset inst h1 hAsA)
            · -- `sSide` is a subtree of `sA`; check `J_i` vs `sA`!
              have hJ_subH : Subtree (.join hSide sSide) hubSide ∨ Subtree (.join sSide hSide) hubSide := hjoin_sub
              rcases hJ_subH with hJ | hJ
              · rcases subtree_nested_or_disjoint inst hnH hJ hsub_sA_H with hJa | hJb | hJc
                · exact hnoHub_sA (subtree_leafSet_subset inst hJa (by simp [hh_in]))
                · cases hJb with
                  | refl => exact hnoHub_sA (by simp [hh_in])
                  | left hJbL => exact Finset.disjoint_left.mp hdisj (subtree_leafSet_subset inst hJbL hsel_sA) hs_in
                  | right hJbR => exact hA_notS (subtree_leafSet_subset inst hJbR hAsA)
                · exact Finset.disjoint_left.mp hJc (by simp [hs_in]) hsel_sA
              · rcases subtree_nested_or_disjoint inst hnH hJ hsub_sA_H with hJa | hJb | hJc
                · exact hnoHub_sA (subtree_leafSet_subset inst hJa (by simp [hh_in]))
                · cases hJb with
                  | refl => exact hnoHub_sA (by simp [hh_in])
                  | left hJbL => exact hA_notS (subtree_leafSet_subset inst hJbL hAsA)
                  | right hJbR => exact Finset.disjoint_left.mp hdisj (subtree_leafSet_subset inst hJbR hsel_sA) hs_in
                · exact Finset.disjoint_left.mp hJc (by simp [hs_in]) hsel_sA
            · exact Finset.disjoint_left.mp h3 hsel_sA hs_in
          -- Since `sA` avoids `hub` and `sel i` and lies inside `branch i`, `sA` contains NO seed edge, so `sA = .leaf (.blkA i j)`!
          obtain ⟨rsA, hrsA⟩ := exists_treeSubtreeAt_of_valid _ sA (subtree_nodup hsub_sA_t hn)
            (subtree_noCrossProducts inst hsub_sA_t hc)
          have hsA_branch : ∀ v ∈ sA.leafSet, inSelBranch inst i v :=
            subtree_avoiding_hub_sel inst i hrsA hnoHub_sA hAsA rfl
          have hsA_leaf : sA = .leaf (.blkA i j) := by
            cases sA with
            | leaf w =>
                have : GadgetRel.blkA i j = w := by simpa using hAsA
                subst this; rfl
            | join x y =>
                obtain ⟨e, hseed, he_sub⟩ := nonleaf_contains_seed inst hn hc hcost hsub_sA_t ⟨x, y, rfl⟩
                rcases hseed with rfl | ⟨i', rfl⟩
                · exact False.elim (hsA_branch .hub (he_sub (by simp)))
                · have hi' : i' = i := hsA_branch (.sel i') (he_sub (by simp))
                  subst i'; exact False.elim (hnoSel_sA (he_sub (by simp)))
          -- Also `blkB i j ∉ hA.leafSet` (since `parent (blkB i j) = some (blkA i j)` and `blkA i j ∉ hA`).
          have hsub_hA_H : Subtree hA hubSide := by
            rcases hjoinA with h1 | h2; exact htr (.left (.refl _)) h1; exact htr (.right (.refl _)) h2
          have hsub_hA_t : Subtree hA t := htr hsub_hA_H hsubH
          obtain ⟨rhA, hrhA⟩ := exists_treeSubtreeAt_of_valid _ hA (subtree_nodup hsub_hA_t hn)
            (subtree_noCrossProducts inst hsub_hA_t hc)
          have hrhA_hub : rhA = .hub := treeSubtreeAt_root_eq_of_hub_mem hrhA hhA
          subst hrhA_hub
          have hB_not_hA : .blkB i j ∉ hA.leafSet := fun h =>
            Finset.disjoint_left.mp hdisjA
              (treeSubtreeAt_parent_mem hrhA h (by simp) (v := .blkB i j) (p := .blkA i j) rfl) hAsA
          -- Therefore `J_A` contains `hub` and `blkA i j` WITHOUT `blkB i j`, contradicting Claim D!
          rcases hjoinA with hJ1 | hJ2
          · have hB_inJ := hub_nonleaf_no_unfinished_blk inst hn hc hcost (htr hJ1 hsubH) ⟨_, _, rfl⟩
              (by simp [hhA]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ1 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ1 h)) i j (by simp [hAsA])
            rw [JoinTree.leafSet_join, hsA_leaf, JoinTree.leafSet_leaf] at hB_inJ
            simp [hB_not_hA] at hB_inJ
          · have hB_inJ := hub_nonleaf_no_unfinished_blk inst hn hc hcost (htr hJ2 hsubH) ⟨_, _, rfl⟩
              (by simp [hhA]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ2 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ2 h)) i j (by simp [hAsA])
            rw [JoinTree.leafSet_join, hsA_leaf, JoinTree.leafSet_leaf] at hB_inJ
            simp [hB_not_hA] at hB_inJ
        rcases hsep_A with ⟨hh, ha⟩ | ⟨hh, ha⟩
        · exact hbad u0 v0 (Or.inl hsub_A) hh ha
        · exact hbad v0 u0 (Or.inr hsub_A) hh ha
      -- Similarly every `blkB i j` (`j.1 < choice i`) belongs to `sSide.leafSet` (since `blkA i j ∈ sSide`,
      -- `blkB i j` cannot belong to `hSide`, and if it joined later it would violate Claim D — even simpler:
      -- wait: could `blkB i j` join AFTER `J_i`? NO! If `blkB i j ∉ sSide.leafSet`, then `J_i` has `hub` and `blkA i j` WITHOUT `blkB i j`, directly contradicting Claim D on `J_i`!!).
      have hB_inS : ∀ j : Fin (inst.gaps i).length, j.1 < choice i → .blkB i j ∈ sSide.leafSet := by
        intro j hj
        have hA_S := hA_inS j hj
        by_contra hB_notS
        have hB_inJ : .blkB i j ∈ hSide.leafSet ∪ sSide.leafSet := by
          rcases hjoin_sub with hJ1 | hJ2
          · have := hub_nonleaf_no_unfinished_blk inst hn hc hcost (htr hJ1 hsubH) ⟨_, _, rfl⟩
              (by simp [hh_in]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ1 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ1 h)) i j (by simp [hA_S])
            simpa [JoinTree.leafSet_join] using this
          · have := hub_nonleaf_no_unfinished_blk inst hn hc hcost (htr hJ2 hsubH) ⟨_, _, rfl⟩
              (by simp [hh_in]) (fun h => hg1_notH (subtree_leafSet_subset inst hJ2 h))
              (fun h => hg2_notH (subtree_leafSet_subset inst hJ2 h)) i j (by simp [hA_S])
            simpa [JoinTree.leafSet_join, Finset.union_comm] using this
        rcases Finset.mem_union.mp hB_inJ with hB_h | hB_s
        · have hsub_h_t : Subtree hSide t := by
            rcases hjoin_sub with h1 | h2
            · exact htr (htr (.left (.refl _)) h1) hsubH
            · exact htr (htr (.right (.refl _)) h2) hsubH
          obtain ⟨rh, hrh⟩ := exists_treeSubtreeAt_of_valid _ hSide (subtree_nodup hsub_h_t hn)
            (subtree_noCrossProducts inst hsub_h_t hc)
          have hrh_hub : rh = .hub := treeSubtreeAt_root_eq_of_hub_mem hrh hh_in
          subst hrh_hub
          have hA_h := treeSubtreeAt_parent_mem hrh hB_h (by simp)
            (v := .blkB i j) (p := .blkA i j) rfl
          exact Finset.disjoint_left.mp hdisj hA_h hA_S
        · exact hB_notS hB_s
      refine ⟨hsubS_H, ?_⟩
      ext v
      simp only [selPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        have hvH : v ∈ hubSide.leafSet := subtree_leafSet_subset inst hsubS_H hv
        have hbr := hS_branch v hv
        cases v with
        | sel i' => simp only [inSelBranch] at hbr; subst hbr; simp [inSelPrefix]
        | selSeed i' => simp only [inSelBranch] at hbr; subst hbr; simp [inSelPrefix]
        | blkA i' j' =>
            simp only [inSelBranch] at hbr; subst i'
            simp [inSelPrefix, (hblkA_iff i j').mp hvH]
        | blkB i' j' =>
            simp only [inSelBranch] at hbr; subst i'
            have hA_H := treeSubtreeAt_parent_mem hrH hvH (by simp)
              (v := .blkB i j') (p := .blkA i j') rfl
            simp [inSelPrefix, (hblkA_iff i j').mp hA_H]
        | _ => exact False.elim hbr
      · intro hv
        cases v with
        | sel i' =>
            simp only [inSelPrefix, decide_eq_true_eq] at hv; subst hv; exact hs_in
        | selSeed i' =>
            simp only [inSelPrefix, decide_eq_true_eq] at hv; subst hv; exact hss_inS
        | blkA i' j' =>
            simp only [inSelPrefix, decide_eq_true_eq] at hv
            rcases hv with ⟨rfl, hlt⟩; exact hA_inS j' hlt
        | blkB i' j' =>
            simp only [inSelPrefix, decide_eq_true_eq] at hv
            rcases hv with ⟨rfl, hlt⟩; exact hB_inS j' hlt
        | _ => simp [inSelPrefix] at hv
    rcases hsep_i with ⟨hh, hs⟩ | ⟨hh, hs⟩
    · exact ⟨b0, hextract a0 b0 (Or.inl hsub_i) hh hs⟩
    · exact ⟨a0, hextract b0 a0 (Or.inr hsub_i) hh hs⟩
  -- Step 5: Sum disjoint selector subtrees inside `hubSide`, add `gate1`, and apply `no_well_gt_capU`.
  choose subSel hsubSel_sub hsubSel_set using hex_selSub
  have hsum_sel : ∑ i : Fin inst.k, COut (unscaledProblem inst) (subSel i) ≤
      COut (unscaledProblem inst) hubSide := by
    refine sum_COut_disjoint_subtrees inst Finset.univ subSel hubSide hnH
      (fun i _ => hsubSel_sub i)
      (fun i _ => ⟨.sel i, by rw [hsubSel_set i]; simp [selPrefixSet, inSelPrefix]⟩)
      (fun i _ j _ hij => ?_)
    rw [hsubSel_set i, hsubSel_set j, Finset.disjoint_left]
    intro v hv1 hv2
    cases v with
    | sel i' => simp [selPrefixSet, inSelPrefix] at hv1 hv2; exact hij (hv1.symm.trans hv2)
    | selSeed i' => simp [selPrefixSet, inSelPrefix] at hv1 hv2; exact hij (hv1.symm.trans hv2)
    | blkA i' _ => simp [selPrefixSet, inSelPrefix] at hv1 hv2; exact hij (hv1.1.symm.trans hv2.1)
    | blkB i' _ => simp [selPrefixSet, inSelPrefix] at hv1 hv2; exact hij (hv1.1.symm.trans hv2.1)
    | _ => simp [selPrefixSet, inSelPrefix] at hv1
  have hcost_sel : ∀ i : Fin inst.k,
      alpha inst * (inst.choiceVal i (choice i) : Rat) ≤ COut (unscaledProblem inst) (subSel i) := by
    intro i
    have heq := selPrefix_subtree_COut_eq inst hn hc hcost i (choice i) (hchoice_le i)
      (subSel i) (htr (hsubSel_sub i) hsubH) (hsubSel_set i)
    have hx0 := (xVal_pos inst).le
    linarith
  have hsum_alpha : alpha inst * (totalChoiceVal inst choice : Rat) ≤
      COut (unscaledProblem inst) hubSide := by
    have h1 : alpha inst * (totalChoiceVal inst choice : Rat) =
        ∑ i : Fin inst.k, alpha inst * (inst.choiceVal i (choice i) : Rat) := by
      unfold totalChoiceVal; rw [← Finset.mul_sum]; push_cast; rfl
    rw [h1]
    exact le_trans (Finset.sum_le_sum fun i _ => hcost_sel i) hsum_sel
  have hlb : alpha inst * (totalChoiceVal inst choice : Rat) + totalPrefixProd inst choice < capU inst := by
    linarith
  have hEq : totalChoiceVal inst choice = inst.target := by
    by_contra hne
    have hgt := no_well_gt_capU inst hne
    linarith
  exact ⟨choice, hchoice_le, hEq⟩

/-- Exact equivalence for the unscaled hub-and-selector tree reduction. -/
theorem reduction_iff_unscaled :
    inst.HasSolution ↔
      ∃ t : JoinTree (GadgetRel inst),
        IsValidPlan (unscaledProblem inst) t ∧ COut (unscaledProblem inst) t < capU inst := by
  constructor
  · intro hsol
    obtain ⟨t, hval, _, hcost⟩ := completeness_unscaled inst hsol
    exact ⟨t, hval, hcost⟩
  · rintro ⟨t, hval, hcost⟩
    exact soundness_unscaled inst hval hcost

/-- **Main Theorem (Theorem 3.1 of the paper — Exact Scaled Reduction Equivalence):**
    For every normalized `k-MC-SUM` instance `inst`, the scaled hub-and-selector instance
    `scaledProblem inst` is a floor-free multiplicative tree query with:
    1. Tree query graph `(queryGraph (scaledProblem inst)).IsTree`,
    2. Positive integer base cardinalities `scaledBaseNat inst v ≥ 1` and rational
       selectivities `0 < scaledSel inst v ≤ 1`,
    3. Exact YES/NO equivalence below `scaledCapU inst`, with every YES witness attaining
       `cherries.length = inst.k + 1` (and every valid plan below `scaledCapU` using only
       the `inst.k + 1` disjoint seed cherries),
    4. An explicit valid attained incumbent plan `t_inc` with `cherries.length = inst.k + 1`
       and `COut < 2 * LScale inst` (giving identical affordable cherry budget `h_D = k + 1`). -/
theorem theorem_3_1_reduction :
    (queryGraph (scaledProblem inst)).IsTree ∧
    (∀ v : GadgetRel inst, 1 ≤ scaledBaseNat inst v) ∧
    (∀ v : GadgetRel inst, 0 < scaledSel inst v ∧ scaledSel inst v ≤ 1) ∧
    (inst.HasSolution ↔
      ∃ t : JoinTree (GadgetRel inst),
        IsValidPlan (scaledProblem inst) t ∧
        (cherries t).length ≤ inst.k + 1 ∧
        COut (scaledProblem inst) t < scaledCapU inst) ∧
    (inst.HasSolution ↔
      ∃ t : JoinTree (GadgetRel inst),
        IsValidPlan (scaledProblem inst) t ∧
        COut (scaledProblem inst) t < scaledCapU inst) ∧
    (∃ t_inc : JoinTree (GadgetRel inst),
      IsValidPlan (scaledProblem inst) t_inc ∧
      (cherries t_inc).length = inst.k + 1 ∧
      COut (scaledProblem inst) t_inc < 2 * LScale inst ∧
      (1 ≤ inst.target → scaledCapU inst < COut (scaledProblem inst) t_inc)) := by
  have hL := LScale_pos inst
  have hnc_iff : ∀ t, NoCrossProducts (scaledProblem inst) t ↔ NoCrossProducts (unscaledProblem inst) t := by
    intro t
    induction t with
    | leaf _ => exact Iff.rfl
    | join l r ihl ihr =>
        simp only [NoCrossProducts, ihl, ihr]
        rfl
  have hval_iff : ∀ t, IsValidPlan (scaledProblem inst) t ↔ IsValidPlan (unscaledProblem inst) t := by
    intro t
    simp only [IsValidPlan, hnc_iff]
  refine ⟨scaledProblem_isTree inst, scaledBaseNat_ge_one inst, scaledSel_mem_Ioc inst, ?_, ?_, ?_⟩
  · constructor
    · intro hsol
      obtain ⟨t, hval, hch, hcost⟩ := completeness_unscaled inst hsol
      refine ⟨t, (hval_iff t).mpr hval, by omega, ?_⟩
      rw [scaledProblem_COut_eq inst t hval.1.1 hval.2]
      exact mul_lt_mul_of_pos_left hcost hL
    · rintro ⟨t, hval, _, hcost⟩
      have hvalU := (hval_iff t).mp hval
      rw [scaledProblem_COut_eq inst t hvalU.1.1 hvalU.2] at hcost
      have hcostU : COut (unscaledProblem inst) t < capU inst := lt_of_mul_lt_mul_left hcost hL.le
      exact soundness_unscaled inst hvalU hcostU
  · constructor
    · intro hsol
      obtain ⟨t, hval, _, hcost⟩ := completeness_unscaled inst hsol
      refine ⟨t, (hval_iff t).mpr hval, ?_⟩
      rw [scaledProblem_COut_eq inst t hval.1.1 hval.2]
      exact mul_lt_mul_of_pos_left hcost hL
    · rintro ⟨t, hval, hcost⟩
      have hvalU := (hval_iff t).mp hval
      rw [scaledProblem_COut_eq inst t hvalU.1.1 hvalU.2] at hcost
      have hcostU : COut (unscaledProblem inst) t < capU inst := lt_of_mul_lt_mul_left hcost hL.le
      exact soundness_unscaled inst hvalU hcostU
  · obtain ⟨t_inc, hval, hch, hcost, hgtU⟩ := attained_incumbent_unscaled inst
    refine ⟨t_inc, (hval_iff t_inc).mpr hval, hch, ?_, ?_⟩
    · rw [scaledProblem_COut_eq inst t_inc hval.1.1 hval.2]
      have hmul := mul_lt_mul_of_pos_left hcost hL
      linarith
    · intro hT1
      rw [scaledProblem_COut_eq inst t_inc hval.1.1 hval.2]
      exact mul_lt_mul_of_pos_left (hgtU hT1) hL

end Parameters

end JoinOrder.Hardness

import JoinOrder.XPComplete
import JoinOrderNext.TreeClsMTTopology

/-!
# Native plans with at most two cherries

Orient every singleton extension with the singleton on the right, leaving both
seeds and all joins of two nonleaves in their original order. This preserves
even the ordered list of cherry supports. The shape characterization needs
neither validity nor a graph; the cost and validity statements work for every
native problem.
-/

namespace JoinOrder.H2

open JoinTree QueryGraph
open TreeClsMT (Reorient)

variable {V : Type*} {t s : JoinTree V}

/-- A seed edge followed by singleton extensions. -/
def One (t : JoinTree V) : Prop :=
  ∃ a b w, t = caterpillar (.join (.leaf a) (.leaf b)) w

/-- Two single-seed wings meet at one junction; only singletons follow. -/
def Two (t : JoinTree V) : Prop :=
  ∃ l r w, One l ∧ One r ∧ t = caterpillar (.join l r) w

def Normal (t : JoinTree V) : Prop := (∃ a, t = .leaf a) ∨ One t ∨ Two t

/-- No associativity moves: only a singleton to the left of a join moves. -/
def orient : JoinTree V → JoinTree V
  | .leaf a => .leaf a
  | .join (.leaf a) (.join l r) => .join (orient (.join l r)) (.leaf a)
  | .join (.leaf a) (.leaf b) => .join (.leaf a) (.leaf b)
  | .join (.join x y) r => .join (orient (.join x y)) (orient r)

theorem orient_reorient (t : JoinTree V) : Reorient t (orient t) := by
  induction t with
  | leaf a => exact .leaf a
  | join l r ihl ihr =>
    cases l with
    | leaf a =>
      cases r with
      | leaf b => exact .straight ihl ihr
      | join _ _ => exact .reverse ihl ihr
    | join _ _ => exact .straight ihl ihr

theorem reorient_leaves (h : Reorient t s) : s.leaves.Perm t.leaves := by
  induction h with
  | leaf => exact .refl _
  | straight _ _ il ir => exact il.append ir
  | reverse _ _ il ir => exact (ir.append il).trans List.perm_append_comm

theorem One.snoc (h : One t) (v : V) : One (.join t (.leaf v)) := by
  obtain ⟨a, b, w, rfl⟩ := h
  exact ⟨a, b, w ++ [v], by rw [caterpillar_append]; rfl⟩

theorem Two.snoc (h : Two t) (v : V) : Two (.join t (.leaf v)) := by
  obtain ⟨l, r, w, hl, hr, rfl⟩ := h
  exact ⟨l, r, w ++ [v], hl, hr, by rw [caterpillar_append]; rfl⟩

variable [DecidableEq V]

theorem reorient_leafSet (h : Reorient t s) : s.leafSet = t.leafSet := by
  ext a
  simpa only [leafSet, List.mem_toFinset] using (reorient_leaves h).mem_iff (a := a)

theorem reorient_cherryCount (h : Reorient t s) : (cherries s).length = (cherries t).length := by
  suffices profile s = profile t by rw [← profile_cherries, ← profile_cherries, this]
  induction h with
  | leaf => rfl
  | straight _ _ il ir => rw [profile, profile, il, ir]
  | reverse _ _ il ir => rw [profile, profile, il, ir, Profile.join_comm]

private theorem cherries_oriented_join (x y r : JoinTree V) :
    cherries (.join (orient (.join x y)) r) = cherries (orient (.join x y)) ++ cherries r := by
  cases x with
  | leaf => cases y <;> rfl
  | join => rfl

theorem orient_cherries (t : JoinTree V) : cherries (orient t) = cherries t := by
  induction t with
  | leaf => rfl
  | join l r ihl ihr =>
    cases l with
    | leaf a =>
      cases r with
      | leaf => rfl
      | join x y =>
        rw [orient, cherries_oriented_join, ihr]
        exact List.append_nil _
    | join x y =>
      rw [orient, cherries_oriented_join, ihl, ihr]
      rfl

/-- Appending to a join, unlike appending to a leaf, cannot make a new cherry. -/
theorem cherries_caterpillar_join (l r : JoinTree V) (w : List V) :
    cherries (caterpillar (.join l r) w) = cherries (.join l r) := by
  induction w generalizing l r with
  | nil => rfl
  | cons v w ih =>
    rw [caterpillar_cons, ih]
    exact List.append_nil _

theorem One.cherryCount (h : One t) : (cherries t).length = 1 := by
  obtain ⟨a, b, w, rfl⟩ := h
  rw [cherries_caterpillar_join]
  rfl

private theorem cherries_join_of_pos {l r : JoinTree V} (h : 0 < (cherries l).length) :
    cherries (.join l r) = cherries l ++ cherries r := by
  cases l with
  | leaf => simp [cherries] at h
  | join => rfl

theorem Two.cherryCount (h : Two t) : (cherries t).length = 2 := by
  obtain ⟨l, r, w, hl, hr, rfl⟩ := h
  rw [cherries_caterpillar_join, cherries_join_of_pos (by rw [hl.cherryCount]; decide),
    List.length_append, hl.cherryCount, hr.cherryCount]

theorem zero_iff (t : JoinTree V) : (cherries t).length = 0 ↔ ∃ a, t = .leaf a := by
  rw [List.length_eq_zero_iff, cherries_eq_nil_iff]

private theorem join_pos (l r : JoinTree V) : 0 < (cherries (.join l r)).length := by
  simp [Nat.pos_iff_ne_zero]

private theorem orient_shape (t : JoinTree V) :
    ((cherries t).length = 1 → One (orient t)) ∧ ((cherries t).length = 2 → Two (orient t)) := by
  induction t with
  | leaf => simp [cherries]
  | join l r ihl ihr =>
    cases l with
    | leaf a =>
      cases r with
      | leaf b =>
        change (1 = 1 → _) ∧ (1 = 2 → _)
        exact ⟨fun _ => ⟨a, b, [], rfl⟩, by omega⟩
      | join x y => exact ⟨fun h => (ihr.1 h).snoc a, fun h => (ihr.2 h).snoc a⟩
    | join x y =>
      have hl := join_pos x y
      rw [cherries_join_of_pos hl, List.length_append]
      cases r with
      | leaf b => exact ⟨fun h => (ihl.1 h).snoc b, fun h => (ihl.2 h).snoc b⟩
      | join u v =>
        have hr := join_pos u v
        exact ⟨by omega, fun h => ⟨_, _, [], ihl.1 (by omega), ihr.1 (by omega), rfl⟩⟩

theorem one_iff (t : JoinTree V) : (cherries t).length = 1 ↔ One (orient t) := by
  refine ⟨(orient_shape t).1, fun h => ?_⟩
  rw [← orient_cherries t]
  exact h.cherryCount

theorem two_iff (t : JoinTree V) : (cherries t).length = 2 ↔ Two (orient t) := by
  refine ⟨(orient_shape t).2, fun h => ?_⟩
  rw [← orient_cherries t]
  exact h.cherryCount

theorem le_two_iff (t : JoinTree V) : (cherries t).length ≤ 2 ↔ Normal (orient t) := by
  rw [Normal, ← zero_iff, orient_cherries, ← one_iff, ← two_iff]
  omega

variable [Fintype V] {p : Problem V}

private theorem crossing_comm {L R : Finset V} :
    HasCrossingEdge p L R ↔ HasCrossingEdge p R L := by
  constructor <;> rintro ⟨a, ha, b, hb, hab⟩ <;> exact ⟨b, hb, a, ha, hab.symm⟩

theorem reorient_noCrossProducts (p : Problem V) (h : Reorient t s) :
    NoCrossProducts p s ↔ NoCrossProducts p t := by
  induction h with
  | leaf => rfl
  | straight hl hr il ir =>
    rw [NoCrossProducts, NoCrossProducts, reorient_leafSet hl, reorient_leafSet hr, il, ir]
  | reverse hl hr il ir =>
    rw [NoCrossProducts, NoCrossProducts, reorient_leafSet hl, reorient_leafSet hr, il, ir,
      crossing_comm]
    exact and_congr_right fun _ => and_comm

theorem reorient_COut (p : Problem V) (h : Reorient t s) : COut p s = COut p t := by
  induction h with
  | leaf => rfl
  | straight hl hr il ir =>
    rw [COut_join, COut_join, reorient_leafSet hl, reorient_leafSet hr, il, ir]
  | reverse hl hr il ir =>
    rw [COut_join, COut_join, reorient_leafSet hl, reorient_leafSet hr, il, ir,
      Finset.union_comm, add_right_comm]

theorem reorient_valid (p : Problem V) (h : Reorient t s) :
    IsValidPlan p s ↔ IsValidPlan p t := by
  rw [IsValidPlan, IsValidPlan, IsFullPlan, IsFullPlan, (reorient_leaves h).nodup_iff,
    reorient_leafSet h, reorient_noCrossProducts p h]

theorem orient_valid (ht : IsValidPlan p t) :
    IsValidPlan p (orient t) ∧ COut p (orient t) = COut p t :=
  ⟨(reorient_valid p (orient_reorient t)).mpr ht, reorient_COut p (orient_reorient t)⟩

theorem normal_of_le_two (ht : IsValidPlan p t) (h : (cherries t).length ≤ 2) :
    IsValidPlan p (orient t) ∧ COut p (orient t) = COut p t ∧ Normal (orient t) :=
  ⟨(orient_valid ht).1, (orient_valid ht).2, (le_two_iff t).mp h⟩

/-- Exact two-cherry plans are precisely the valid two-wing forms up to child swaps. -/
theorem two_valid_iff (ht : IsValidPlan p t) :
    (cherries t).length = 2 ↔
    ∃ s, Reorient t s ∧ IsValidPlan p s ∧ COut p s = COut p t ∧ Two s := by
  constructor
  · exact fun h => ⟨orient t, orient_reorient t, (orient_valid ht).1, (orient_valid ht).2,
      (two_iff t).mp h⟩
  · rintro ⟨s, hs, _, _, h⟩
    exact (reorient_cherryCount hs).symm.trans h.cherryCount

variable [DecidableRel p.Adj] {U : ℚ}

/-- With three or more relations the root is not itself a cherry. Thus a strict
improver can pay for the root and every cherry in one affordable matching. -/
theorem cherries_le_hD (h0 : ∀ S, 0 ≤ p.card S) (hn : 3 ≤ Fintype.card V)
    (ht : IsValidPlan p t) (hu : COut p t < U) :
    (cherries t).length ≤ XPComplete.hD p U := by
  obtain ⟨L, hL, ha⟩ := exists_affordableMatching_of_cherryCount h0 (by simpa using hn)
    (on_univ_iff_valid.mpr ht) hu le_rfl
  obtain ⟨M, hM⟩ := (XPComplete.affordableAt_iff (U := U) h0).mpr ⟨L, ha, hL⟩
  exact XPComplete.le_hD h0 hM

theorem normal_of_hD_le_two (h0 : ∀ S, 0 ≤ p.card S) (hn : 3 ≤ Fintype.card V)
    (hd : XPComplete.hD p U ≤ 2) (ht : IsValidPlan p t) (hu : COut p t < U) :
    IsValidPlan p (orient t) ∧ COut p (orient t) = COut p t ∧
      (One (orient t) ∨ Two (orient t)) := by
  obtain ⟨hv, hc, h⟩ := normal_of_le_two ht ((cherries_le_hD h0 hn ht hu).trans hd)
  refine ⟨hv, hc, h.resolve_left ?_⟩
  rintro ⟨a, ha⟩
  have hcard := congrArg Finset.card hv.1.2
  rw [ha, leafSet_leaf, Finset.card_singleton, Finset.card_univ] at hcard
  omega

theorem strict_iff_of_hD_le_two (h0 : ∀ S, 0 ≤ p.card S) (hn : 3 ≤ Fintype.card V)
    (hd : XPComplete.hD p U ≤ 2) :
    (∃ t, IsValidPlan p t ∧ COut p t < U) ↔
    ∃ t, IsValidPlan p t ∧ COut p t < U ∧ (One t ∨ Two t) := by
  constructor
  · rintro ⟨t, ht, hu⟩
    obtain ⟨hv, hc, h⟩ := normal_of_hD_le_two h0 hn hd ht hu
    exact ⟨orient t, hv, hc.trans_lt hu, h⟩
  · rintro ⟨t, ht, hu, _⟩
    exact ⟨t, ht, hu⟩

/-! ## Seed and junction keys
The finite search space is an overapproximation, not a feasibility claim for
every triple. Use the executable ordered-pair scan, not a powerset of vertices.
-/

/-- Left seed, right seed, then the crossing edge at their junction. -/
abbrev Key (V : Type*) := Finset V × Finset V × Finset V

def keys (p : Problem V) [DecidableRel p.Adj] : Finset (Key V) :=
  let E := XPComplete.edges p
  E ×ˢ (E ×ˢ E)

def HasKey (p : Problem V) (t : JoinTree V) (k : Key V) : Prop :=
  ∃ l r w x y, t = caterpillar (.join l r) w ∧ One l ∧ One r ∧
    cherries l = [k.1] ∧ cherries r = [k.2.1] ∧ x ∈ l.leafSet ∧ y ∈ r.leafSet ∧
    CrossAdj p x y ∧ k.2.2 = {x, y}

theorem keys_card (p : Problem V) [DecidableRel p.Adj] :
    (keys p).card = (XPComplete.edges p).card ^ 3 := by
  simp [keys, pow_succ, mul_assoc]

theorem keys_card_le (p : Problem V) [DecidableRel p.Adj] :
    (keys p).card ≤ Fintype.card V ^ 6 := by
  have h : (XPComplete.edges p).card ≤ Fintype.card V ^ 2 := by
    unfold XPComplete.edges
    exact Finset.card_image_le.trans
      ((Finset.card_le_univ _).trans (by rw [Fintype.card_prod, pow_two]))
  rw [keys_card, show 6 = 2 * 3 by decide, pow_mul]
  exact Nat.pow_le_pow_left h _

theorem keys_card_le_tree (hg : (queryGraph p).IsTree) :
    (keys p).card ≤ (Fintype.card V - 1) ^ 3 := by
  have sub : XPComplete.edges p ⊆ (queryGraph p).edgeFinset.image Sym2.toFinset := by
    rw [XPComplete.edges_eq]
    intro e he
    obtain ⟨x, y, hxy, ha, rfl⟩ := mem_queryEdges.mp he
    exact Finset.mem_image.mpr ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr
      (show (queryGraph p).Adj x y from ⟨hxy, ha⟩), Sym2.toFinset_mk_eq⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  have hn := hg.card_edgeFinset
  rw [keys_card]
  exact Nat.pow_le_pow_left (by omega) _

variable {S : Finset V}

omit [DecidableRel p.Adj] in
theorem on_caterpillar_base {w : List V} (ht : On p S (caterpillar t w)) : On p t.leafSet t := by
  induction w generalizing t S with
  | nil => exact ⟨rfl, ht.2⟩
  | cons v w ih => exact (joinChildren (ih ht)).1

private theorem crossing_edge {l r : JoinTree V} (ht : On p S (.join l r)) :
    ∃ x ∈ l.leafSet, ∃ y ∈ r.leafSet, CrossAdj p x y ∧ {x, y} ∈ XPComplete.edges p := by
  obtain ⟨_, _, _, hd, ⟨x, hx, y, hy, hxy⟩, _⟩ := joinChildren ht
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rw [XPComplete.edges_eq]
  exact mem_queryEdges.mpr ⟨x, y, fun h => Finset.disjoint_left.mp hd hx (h ▸ hy), hxy, rfl⟩

theorem One.exists_seed (h : One t) (ht : On p S t) :
    ∃ e ∈ XPComplete.edges p, cherries t = [e] := by
  obtain ⟨a, b, w, rfl⟩ := h
  obtain ⟨x, hx, y, hy, _, he⟩ := crossing_edge (on_caterpillar_base ht)
  simp only [leafSet_leaf, Finset.mem_singleton] at hx hy
  subst x y
  exact ⟨{a, b}, he, by rw [cherries_caterpillar_join]; rfl⟩

theorem Two.exists_key (h : Two t) (ht : On p S t) : ∃ k ∈ keys p, HasKey p t k := by
  obtain ⟨l, r, w, hl, hr, rfl⟩ := h
  have hj := on_caterpillar_base ht
  obtain ⟨hlv, hrv, _⟩ := joinChildren hj
  obtain ⟨e, he, hleft⟩ := hl.exists_seed hlv
  obtain ⟨f, hf, hright⟩ := hr.exists_seed hrv
  obtain ⟨x, hx, y, hy, hxy, hb⟩ := crossing_edge hj
  exact ⟨(e, f, {x, y}), Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr ⟨hf, hb⟩⟩,
    l, r, w, x, y, rfl, hl, hr, hleft, hright, hx, hy, hxy, rfl⟩

/-- A graph-independent shape test on the left; a finite, edge-indexed cover on the right. -/
theorem keyed_iff (ht : IsValidPlan p t) :
    (cherries t).length = 2 ↔ ∃ k ∈ keys p, HasKey p (orient t) k := by
  rw [two_iff]
  constructor
  · exact fun h => h.exists_key (on_univ_iff_valid.mpr (orient_valid ht).1)
  · rintro ⟨_, _, l, r, w, _, _, he, hl, hr, _⟩
    exact ⟨l, r, w, hl, hr, he⟩

end JoinOrder.H2

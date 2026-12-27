module

public import JoinOrderNext.TreeClsGraphCore
public import JoinOrderNext.TreeClsGraphComb

@[expose] public section

/-!
# Counting marked vertices by splitting a tree at an edge

Root each half at its endpoint of the cut. Suppressing unary steps costs nothing,
while each branching step consumes one port of a forbidden comb. A nonterminal
target can be charged at a port as well; this is what distinguishes anchors from leaves.
-/

namespace JoinOrder.TreeClsGraph

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] {T : SimpleGraph U} {x y z : U}

open CombLine

/-- The side of the cut edge `xy` containing `y`. -/
private def side (T : SimpleGraph U) (x y : U) : Finset U :=
  (cone T x y).toFinset

omit [DecidableEq U] in
private theorem mem_side : z ∈ side T x y ↔ z ∈ cone T x y := by
  simp [side]

private theorem cover_sides (ht : T.IsTree) (hxy : T.Adj x y) :
    (univ : Finset U) ⊆ side T x y ∪ side T y x := by
  intro v _
  rw [mem_union, mem_side, mem_side]
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath y v
  by_cases hx : x ∈ p.support
  · obtain ⟨q, r, _, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hx
    exact .inr ⟨⟨r, hr⟩, fun h => hp.ne_of_mem_support_of_append hxy.ne.symm
      q.start_mem_support h rfl⟩
  · exact .inl ⟨⟨p, hp⟩, hx⟩

omit [DecidableEq U] in
private theorem side_lt (ht : T.IsTree) (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : x ≠ z) :
    (side T y z).card < (side T x y).card := by
  apply card_lt_card
  refine ⟨fun _ h => mem_side.mpr (nest ht hxy hyz hxz (mem_side.mp h)), ?_⟩
  exact fun rev => fresh (mem_side.mp (rev (mem_side.mpr (tip hxy)))) rfl

private def children (T : SimpleGraph U) (x y : U) := (T.neighborFinset y).erase x

private theorem mem_children : z ∈ children T x y ↔ z ≠ x ∧ T.Adj y z := by
  simp [children]

private theorem card_children (h : T.Adj x y) :
    (children T x y).card + 1 = T.degree y := by
  exact card_erase_add_one (by simpa using h.symm : x ∈ T.neighborFinset y)

private theorem cover_children (S : Finset U) (x y : U) :
    S ∩ side T x y ⊆ (S ∩ {y}) ∪ (children T x y).biUnion (fun z => S ∩ side T y z) := by
  intro v hv
  obtain ⟨hS, hr⟩ := mem_inter.mp hv
  suffices v = y ∨ ∃ z ∈ children T x y, v ∈ side T y z by
    simpa [mem_union, mem_inter, mem_biUnion, hS] using this
  obtain ⟨⟨p, hp⟩, havoid⟩ := mem_side.mp hr
  cases p with
  | nil => exact .inl rfl
  | @cons _ z _ ha p =>
    obtain ⟨htail, hy⟩ := (Walk.cons_isPath_iff ha p).mp hp
    have hne : z ≠ x := by
      rintro rfl
      exact havoid (List.mem_cons_of_mem _ p.start_mem_support)
    exact .inr ⟨z, mem_children.mpr ⟨hne, ha⟩, mem_side.mpr ⟨⟨p, htail⟩, hy⟩⟩

private theorem port_recursion {b c : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    c + b * (b ^ n * (n * c + 1)) ≤ b ^ (n + 1) * ((n + 1) * c + 1) := by
  have hp : 1 ≤ b ^ (n + 1) := Nat.one_le_pow _ _ hb
  have hc : c ≤ b ^ (n + 1) * c := Nat.le_mul_of_pos_left _ hp
  rw [Nat.add_mul n 1 c, one_mul, add_right_comm (n * c), Nat.mul_add _ (n * c + 1),
    pow_succ' b, mul_assoc, add_comm c]
  rw [pow_succ'] at hc
  exact Nat.add_le_add_left hc _

/-- A port is forced by a split or by an internal marked vertex. `c` charges
the latter (zero when counting leaves, one when counting anchors). -/
private theorem side_bound (ht : T.IsTree) (S : Finset U) (b c : ℕ)
    (hb : 1 ≤ b) (hd : ∀ v, T.degree v ≤ b + 1)
    (hc : ∀ v ∈ S, 2 ≤ T.degree v → 1 ≤ c)
    (line : ℕ → U → U → Prop)
    (nil : ∀ {x y}, T.Adj x y → line 0 x y)
    (skip : ∀ {n x y z}, T.Adj x y → x ≠ z → line n y z → line n x y)
    (port : ∀ {n x y z}, T.Adj x y → T.Adj y z → x ≠ z →
      (3 ≤ T.degree y ∨ y ∈ S) → line n y z → line (n + 1) x y)
    (x y : U) (hxy : T.Adj x y) (n : ℕ) (hn : ¬line (n + 1) x y) :
    (S ∩ side T x y).card ≤ b ^ n * (n * c + 1) := by
  have split := (card_le_card (cover_children (T := T) S x y)).trans (card_union_le _ _)
  have count := card_children hxy
  have single : (S ∩ {y}).card ≤ 1 := by
    simpa using card_le_card (inter_subset_right (s₁ := S) (s₂ := {y}))
  by_cases hem : (children T x y).Nonempty
  · have degree : 2 ≤ T.degree y := by
      have := card_pos.mpr hem
      omega
    by_cases tagged : 3 ≤ T.degree y ∨ y ∈ S
    · cases n with
      | zero =>
        obtain ⟨z, hz⟩ := hem
        obtain ⟨hne, ha⟩ := mem_children.mp hz
        exact (hn (port hxy ha hne.symm tagged (nil ha))).elim
      | succ n =>
        have cost : (S ∩ {y}).card ≤ c := by
          by_cases hy : y ∈ S
          · exact single.trans (hc y hy degree)
          · simp [hy, inter_singleton_of_notMem]
        apply split.trans
        apply le_trans _ (port_recursion hb n)
        refine Nat.add_le_add cost ?_
        refine (card_biUnion_le_card_mul _ _ (b ^ n * (n * c + 1)) ?_).trans
          (Nat.mul_le_mul_right _ (by have := hd y; omega))
        intro z hz
        obtain ⟨hne, ha⟩ := mem_children.mp hz
        exact side_bound ht S b c hb hd hc line nil skip port y z ha n
          (fun h => hn (port hxy ha hne.symm tagged h))
    · have hnot : y ∉ S := fun hy => tagged (.inr hy)
      have unary : (children T x y).card ≤ 1 := by
        have : ¬3 ≤ T.degree y := fun h => tagged (.inl h)
        omega
      rw [inter_singleton_of_notMem hnot, card_empty, zero_add] at split
      apply split.trans
      refine (card_biUnion_le_card_mul _ _ (b ^ n * (n * c + 1)) ?_).trans ?_
      · intro z hz
        obtain ⟨hne, ha⟩ := mem_children.mp hz
        exact side_bound ht S b c hb hd hc line nil skip port y z ha n
          (fun h => hn (skip hxy hne.symm h))
      · simpa only [one_mul] using Nat.mul_le_mul_right (b ^ n * (n * c + 1)) unary
  · simp only [not_nonempty_iff_eq_empty.mp hem, biUnion_empty, card_empty, add_zero] at split
    exact split.trans (single.trans (Nat.mul_pos (Nat.one_le_pow _ _ hb) (Nat.succ_pos _)))
termination_by (side T x y).card
decreasing_by all_goals exact side_lt ht hxy ha hne.symm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem add_port {deep : Bool} {n : ℕ} {x y z : Core G}
    (ha : (coreGraph G).Adj x y) (hz : (coreGraph G).Adj y z) (hne : x ≠ z)
    (tag : 3 ≤ (coreGraph G).degree y ∨ (deep = false ∧ 0 < pendantCount G y))
    (tail : CombLine G deep n y.val z.val) : CombLine G deep (n + 1) x.val y.val := by
  have hxz : x.val ≠ z.val := fun h => hne (Subtype.ext h)
  rcases tag with h | ⟨rfl, h⟩
  · have hc := card_children ha
    have hh : 0 < ((children (coreGraph G) x y).erase z).card := by
      rw [card_erase_of_mem (mem_children.mpr ⟨hne.symm, hz⟩)]
      omega
    obtain ⟨a, haz⟩ := card_pos.mp hh
    obtain ⟨haz, hc⟩ := mem_erase.mp haz
    obtain ⟨hax, hya⟩ := mem_children.mp hc
    exact .port ha hxz hya (fun e => hax (Subtype.ext e)) (fun e => haz (Subtype.ext e))
      (fun _ => (mem_coreVerts_iff.mp a.property).2) tail
  · obtain ⟨a, hv⟩ := card_pos.mp h
    obtain ⟨hya, hd⟩ := (mem_filter.mp hv).2
    have hneCore : ∀ v : Core G, a ≠ v.val := by
      intro v he
      have := (mem_coreVerts_iff.mp v.property).2
      rw [he] at hd
      omega
    exact .port ha hxz hya (hneCore x) (hneCore z) (by simp) tail

/-- Bounding marks by ruling out eligible port sequences. Nonterminal marks
must have a pendant, and can only be charged in the one-edge-tooth case. -/
private theorem count_marks (hG : G.IsTree)
    (S : Finset (Core G)) {deep : Bool} {b n : ℕ} (hb : 1 ≤ b)
    (hd : ∀ v, (coreGraph G).degree v ≤ b + 1)
    (hs : ∀ y ∈ S, 2 ≤ (coreGraph G).degree y → deep = false ∧ 0 < pendantCount G y)
    (hn : ¬ HasTopMinor (comb (n + 1) (if deep then 2 else 1)) G) :
    S.card ≤ 2 * (b ^ n * (n * (if deep then 0 else 1) + 1)) := by
  rcases subsingleton_or_nontrivial (Core G) with h | h
  · apply (card_le_univ S).trans
    apply (Fintype.card_le_one_iff_subsingleton.mpr h).trans
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ hb) (Nat.succ_pos _))
  obtain ⟨x⟩ := (inferInstance : Nonempty (Core G))
  have ht := coreGraph_isTree hG ⟨x.val, x.property⟩
  obtain ⟨y, hxy⟩ := ht.connected.preconnected.exists_adj_of_nontrivial x
  have aux (u v : Core G) (huv : (coreGraph G).Adj u v) :
      (S ∩ side (coreGraph G) u v).card ≤ b ^ n * (n * (if deep then 0 else 1) + 1) := by
    refine side_bound ht S b _ hb hd ?_ (fun k a d => CombLine G deep k a.val d.val)
      (fun h => .nil h) (fun h hne t => .skip h (fun e => hne (Subtype.ext e)) t)
      ?_ u v huv n (fun line => hn (line.hasTopMinor hG))
    · intro a ha hdeg
      simp [(hs a ha hdeg).1]
    · intro k a d z had hdz hne mark tail
      apply add_port had hdz hne _ tail
      refine mark.imp_right (fun hm => hs d hm ?_)
      have hchild := card_pos.mpr (show (children (coreGraph G) a d).Nonempty from
        ⟨z, mem_children.mpr ⟨hne.symm, hdz⟩⟩)
      have := card_children had
      omega
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add (aux x y hxy) (aux y x hxy.symm))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  have sideMem := cover_sides ht hxy (mem_univ v)
  simpa only [mem_union, mem_inter, hv, true_and] using sideMem

variable {s t : ℕ}

/-- Splitting at any core edge charges the two resulting sides separately. -/
theorem coreLeafCount_le_of_excludes (hG : G.IsTree) (ht : 1 ≤ t)
    (hS : ¬ HasTopMinor (spider2 s) G) (hD : ¬ HasTopMinor (doubleComb t) G) :
    coreLeafCount G ≤ 2 * max 1 (s - 2) ^ (t - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h := count_marks (G := G) (deep := true) (n := n) (b := max 1 (s - 2))
    hG (univ.filter fun v : Core G => (coreGraph G).degree v = 1)
    (le_max_left _ _) (fun v => by have := coreDegree_lt hG hS v; omega)
    (fun v hv d => by have := (mem_filter.mp hv).2; omega)
    hD
  simpa [coreLeafCount] using h

/-- The core-leaf obstruction bound, without any closure hypothesis on `G`. -/
theorem coreLeafCount_bound (hG : G.IsTree) (hs : 4 ≤ s) (ht : 2 ≤ t)
    (hS : ¬ HasTopMinor (spider2 s) G) (hD : ¬ HasTopMinor (doubleComb t) G) :
    coreLeafCount G ≤ (s - 1) * (s - 2) ^ (t - 1) := by
  have h := coreLeafCount_le_of_excludes hG (by omega) hS hD
  rw [max_eq_right (by omega : 1 ≤ s - 2)] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- Only anchor-bearing vertices are charged on unary stretches, not the entire core. -/
theorem pendantAnchorCount_bound (hG : G.IsTree) (ht : 1 ≤ t)
    (hS : ¬ HasTopMinor (spider2 s) G) (hB : ¬ HasTopMinor (regularComb t) G) :
    pendantAnchorCount G ≤ 2 * (max 1 (s - 2) ^ (t - 1) * t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h := count_marks (G := G) (deep := false) (n := n) (b := max 1 (s - 2))
    hG (pendantBearingCoreVerts G)
    (le_max_left _ _) (fun v => by have := coreDegree_lt hG hS v; omega)
    (fun _ hv _ => ⟨rfl,(mem_filter.mp hv).2⟩)
    hB
  simpa [pendantAnchorCount] using h

end
end JoinOrder.TreeClsGraph

import JoinOrder.QueryGraph

/-!
# Count dynamic programming on a complete query graph

When the charge of a join depends only on the size of its support, every
positive split of that size is realizable on the clique. The count recurrence
therefore gives the exact root-inclusive `COut` on every nonempty support.
-/

namespace JoinOrder.UniformClique

/-- Minimum over the `n + 1` possible positive left sizes for a support of size `n + 2`.
    Index `i` stands for size `i.val + 1`. -/
def splitMin (n : Nat) (f : Fin (n + 1) → Rat) : Rat :=
  (Finset.univ.image f).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Count DP for join charges `c`. The unused state at size zero is set to zero. -/
def D (c : Nat → Rat) : Nat → Rat
  | 0 => 0
  | 1 => 0
  | n + 2 => c (n + 2) + splitMin n (fun i => D c (i.val + 1) + D c (n + 2 - (i.val + 1)))
  termination_by k => k
  decreasing_by all_goals have hi := i.isLt; omega

@[simp] theorem D_one (c : Nat → Rat) : D c 1 = 0 := by rw [D]

theorem D_step (c : Nat → Rat) (n : Nat) :
    D c (n + 2) = c (n + 2) + splitMin n (fun i => D c (i.val + 1) + D c (n + 2 - (i.val + 1))) := by
  rw [D]

private theorem D_le_split (c : Nat → Rat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    D c (a + b) ≤ c (a + b) + (D c a + D c b) := by
  let n := a + b - 2
  let i : Fin (n + 1) := ⟨a - 1, by dsimp [n]; omega⟩
  let f : Fin (n + 1) → Rat := fun j => D c (j.val + 1) + D c (n + 2 - (j.val + 1))
  have hsize : a + b = n + 2 := by dsimp [n]; omega
  have hleft : i.val + 1 = a := by dsimp [i]; omega
  have hright : n + 2 - (i.val + 1) = b := by omega
  have hmem : D c a + D c b ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by dsimp [f]; rw [hright, hleft]⟩
  have hmin : splitMin n f ≤ D c a + D c b := Finset.min'_le _ _ hmem
  calc
    D c (a + b) = c (a + b) + splitMin n f := by rw [hsize, D_step]
    _ ≤ c (a + b) + (D c a + D c b) := add_le_add_right hmin _

private theorem D_eq_split (c : Nat → Rat) {k : Nat} (hk : 2 ≤ k) :
    ∃ a b, 0 < a ∧ 0 < b ∧ a + b = k ∧ D c k = c k + (D c a + D c b) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = n + 2 := ⟨k - 2, by omega⟩
  let f : Fin (n + 1) → Rat := fun i => D c (i.val + 1) + D c (n + 2 - (i.val + 1))
  have hmin : splitMin n f ∈ Finset.univ.image f := Finset.min'_mem _ _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmin
  have hlt := i.isLt
  refine ⟨i.val + 1, n + 2 - (i.val + 1), by omega, by omega, by omega, ?_⟩
  rw [D_step]
  exact congrArg (c (n + 2) + ·) hi.symm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete loopless adjacency with a charge determined by support size. -/
def problem (c : Nat → Rat) : Problem V where
  Adj x y := x ≠ y
  card S := c S.card

/-- The count DP bounds the cost of every valid plan on the given support. -/
theorem lower (c : Nat → Rat) (S : Finset V) : Lower (problem c) S (D c S.card) := by
  intro t
  induction t generalizing S with
  | leaf v =>
      intro h
      rw [← h.1]
      simp
  | join l r ihl ihr =>
      intro h
      obtain ⟨hl, hr, hsplit⟩ := joinChildren h
      obtain ⟨hcard, hleft, hright⟩ := legalCard hsplit
      rw [COut_join, hsplit.1]
      change D c S.card ≤ c S.card + COut (problem c) l + COut (problem c) r
      rw [hcard]
      linarith only [D_le_split c hleft hright, ihl _ hl, ihr _ hr]

private theorem join_on (c : Nat → Rat) {L R : Finset V} {l r : JoinTree V}
    (hl : On (problem c) L l) (hr : On (problem c) R r)
    (hd : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty) :
    On (problem c) (L ∪ R) (.join l r) := by
  refine ⟨by rw [JoinTree.leafSet_join, hl.1, hr.1], ?_, ?_⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    refine ⟨hl.2.1, hr.2.1, fun x hx y hy heq => ?_⟩
    subst y
    have hdisj : Disjoint l.leafSet r.leafSet := by simpa only [hl.1, hr.1] using hd
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  · refine ⟨?_, hl.2.2, hr.2.2⟩
    rw [hl.1, hr.1]
    obtain ⟨x, hx⟩ := hL
    obtain ⟨y, hy⟩ := hR
    exact ⟨x, hx, y, hy, Or.inl (fun h => Finset.disjoint_left.mp hd hx (h ▸ hy))⟩

private theorem exists_on_cost (c : Nat → Rat) (n : Nat) (S : Finset V)
    (hcard : S.card = n) (hpos : 0 < n) :
    ∃ t, On (problem c) S t ∧ COut (problem c) t = D c S.card := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
      by_cases hone : n = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hone)
        exact ⟨.leaf v, ⟨JoinTree.leafSet_leaf v, by simp, trivial⟩, by simp⟩
      · obtain ⟨a, b, ha, hb, hab, hmin⟩ := D_eq_split c (show 2 ≤ n by omega)
        obtain ⟨L, hLS, hL⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
        let R := S \ L
        have hR : R.card = b := by
          change (S \ L).card = b
          rw [Finset.card_sdiff_of_subset hLS]
          omega
        have hunion : L ∪ R = S := Finset.union_sdiff_of_subset hLS
        obtain ⟨l, hl, hcl⟩ := ih a (by omega) L hL ha
        obtain ⟨r, hr, hcr⟩ := ih b (by omega) R hR hb
        refine ⟨.join l r, hunion ▸ join_on c hl hr Finset.disjoint_sdiff
          (Finset.card_pos.mp (hL.symm ▸ ha)) (Finset.card_pos.mp (hR.symm ▸ hb)), ?_⟩
        rw [COut_join, hl.1, hr.1, hunion, hcl, hcr]
        change c S.card + D c L.card + D c R.card = D c S.card
        rw [hcard, hL, hR, hmin, add_assoc]

/-- Every nonempty support has a valid plan attaining the count DP value. -/
theorem attained (c : Nat → Rat) {S : Finset V} (hS : S.Nonempty) :
    Attained (problem c) S (D c S.card) :=
  ⟨exists_on_cost c S.card S rfl (Finset.card_pos.mpr hS), lower c S⟩

/-- On a nonempty finite clique, the count DP value is the optimal `COut`. -/
theorem exists_optimal [Nonempty V] (c : Nat → Rat) :
    ∃ t : JoinTree V, IsOptimalPlan (problem c) t ∧
      COut (problem c) t = D c (Fintype.card V) := by
  obtain ⟨⟨t, ht, hcost⟩, hlower⟩ := attained c (Finset.univ_nonempty (α := V))
  refine ⟨t, ⟨on_univ_iff_valid.mp ht, fun t' ht' => ?_⟩, ?_⟩
  · rw [hcost]
    exact hlower t' (on_univ_iff_valid.mpr ht')
  · simpa only [Finset.card_univ] using hcost

/-- Charge from a uniform base cardinality and edge factor, with a floor. -/
def uniformCost (F b f : Rat) (k : Nat) : Rat := max F (b ^ k * f ^ k.choose 2)

theorem exists_optimal_uniform [Nonempty V] (F b f : Rat) :
    ∃ t : JoinTree V, IsOptimalPlan (problem (uniformCost F b f)) t ∧
      COut (problem (uniformCost F b f)) t = D (uniformCost F b f) (Fintype.card V) :=
  exists_optimal (uniformCost F b f)

end JoinOrder.UniformClique

import JoinOrder.PotentialChart

/-!
# Key prices on arbitrary incidence families

`B x` lists the relations containing `x`. Repeated incidence sets are allowed:
two distinct attributes can occur in exactly the same relations. Prices can have
either sign. The identities need distinct leaves, not connectivity or acyclicity.
-/

open JoinOrder.QueryGraph JoinOrder.PotentialChart

namespace JoinOrder.HypergraphPotential

variable {V K : Type*} [DecidableEq V]

def crossingKeys (keys : Finset K) (B : K → Finset V) (L R : Finset V) : Finset K :=
  keys.filter fun x => (L ∩ B x).Nonempty ∧ (R ∩ B x).Nonempty

def excess (B : K → Finset V) (x : K) (S : Finset V) : ℕ :=
  (S ∩ B x).card - 1

@[simp] theorem excess_leaf (B : K → Finset V) (x : K) (v : V) : excess B x {v} = 0 := by
  exact Nat.sub_eq_zero_of_le ((Finset.card_le_card Finset.inter_subset_left).trans
    (Finset.card_singleton v).le)

/-- Additive form avoids losing information to truncated subtraction. -/
theorem excess_union (B : K → Finset V) (x : K) {L R : Finset V} (hd : Disjoint L R) :
    excess B x (L ∪ R) = excess B x L + excess B x R +
      if (L ∩ B x).Nonempty ∧ (R ∩ B x).Nonempty then 1 else 0 := by
  have h : Disjoint (L ∩ B x) (R ∩ B x) :=
    hd.mono Finset.inter_subset_left Finset.inter_subset_left
  simp only [excess, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint h,
    ← Finset.card_pos]
  split <;> omega

theorem excess_step [DecidableEq K] {keys : Finset K} (B : K → Finset V) {x : K}
    (hx : x ∈ keys) {L R : Finset V} (hd : Disjoint L R) :
    excess B x (L ∪ R) - excess B x L - excess B x R =
      if x ∈ crossingKeys keys B L R then 1 else 0 := by
  rw [excess_union B x hd]
  simp only [crossingKeys, Finset.mem_filter, hx, true_and]
  omega

/-- Sum over internal joins, including the root. -/
def joinSum {A : Type*} [Zero A] [Add A] (weight : Finset V → Finset V → A) : JoinTree V → A
  | .leaf _ => 0
  | .join l r => joinSum weight l + joinSum weight r + weight l.leafSet r.leafSet

private theorem joinSum_eq {A : Type*} [Zero A] [Add A] (φ : Finset V → A)
    (weight : Finset V → Finset V → A) (hleaf : ∀ v, φ {v} = 0)
    (hstep : ∀ L R, L.Nonempty → R.Nonempty → Disjoint L R →
      φ (L ∪ R) = φ L + φ R + weight L R) (t : JoinTree V) (ht : t.leaves.Nodup) :
    joinSum weight t = φ t.leafSet := by
  induction t with
  | leaf v => simp [joinSum, hleaf]
  | join l r ihl ihr =>
    have h := List.nodup_append.mp ht
    rw [joinSum, ihl h.1, ihr h.2.1, JoinTree.leafSet_join,
      hstep _ _ (leafSet_nonempty l) (leafSet_nonempty r) (children_leafSets_disjoint l r ht)]

variable (keys : Finset K) (B : K → Finset V)

/-- One key participates in exactly `r - 1` merges when it occurs in `r` leaves. -/
theorem mergeCount_eq [DecidableEq K] {x : K} (hx : x ∈ keys)
    (t : JoinTree V) (ht : t.leaves.Nodup) :
    joinSum (fun L R => if x ∈ crossingKeys keys B L R then 1 else 0) t = excess B x t.leafSet := by
  apply joinSum_eq _ _ (excess_leaf B x) _ t ht
  intro L R _ _ hd
  simpa only [crossingKeys, Finset.mem_filter, hx, true_and] using excess_union B x hd

/-- The signed key potential as a support potential for the existing charts. -/
def keyPotential (π : K → Rat) : Potential V where
  val S := ∑ x ∈ keys, π x * (excess B x S : Rat)
  leaf_zero v := by simp

theorem keyPotential_union (π : K → Rat) {L R : Finset V} (hd : Disjoint L R) :
    (keyPotential keys B π).val (L ∪ R) =
      (keyPotential keys B π).val L + (keyPotential keys B π).val R +
        ∑ x ∈ crossingKeys keys B L R, π x := by
  simp only [keyPotential, crossingKeys, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [excess_union B x hd]
  split <;> simp [mul_add]

theorem crossingPrices_eq (π : K → Rat) (t : JoinTree V) (ht : t.leaves.Nodup) :
    joinSum (fun L R => ∑ x ∈ crossingKeys keys B L R, π x) t =
      ∑ x ∈ keys, π x * (excess B x t.leafSet : Rat) :=
  joinSum_eq (keyPotential keys B π).val _ (keyPotential keys B π).leaf_zero
    (fun _ _ _ _ hd => keyPotential_union keys B π hd) t ht

/-- Subtract one *in signed arithmetic* per join, even at a Cartesian join. -/
theorem multiKeyExcess_eq (t : JoinTree V) (ht : t.leaves.Nodup) :
    joinSum (fun L R => ((crossingKeys keys B L R).card : Rat) - 1) t =
      (∑ x ∈ keys, (excess B x t.leafSet : Rat)) - ((t.leafSet.card : Rat) - 1) := by
  apply joinSum_eq (fun S => (∑ x ∈ keys, (excess B x S : Rat)) - ((S.card : Rat) - 1))
    _ (by simp) _ t ht
  intro L R _ _ hd
  have h := keyPotential_union keys B (fun _ => 1) hd
  simp [keyPotential] at h
  rw [h, Finset.card_union_of_disjoint hd, Nat.cast_add]
  ring

/-- For nonempty keys on a connected instance this is the cycle rank of
the bipartite incidence graph: incidences minus vertices plus one. -/
theorem incidenceRank [Fintype V] (hne : ∀ x ∈ keys, (B x).Nonempty)
    {t : JoinTree V} (ht : IsFullPlan t) :
    joinSum (fun L R => ((crossingKeys keys B L R).card : Rat) - 1) t =
      (∑ x ∈ keys, ((B x).card : Rat)) - (Fintype.card V + (keys.card : Rat)) + 1 := by
  rw [multiKeyExcess_eq keys B t ht.1, ht.2]
  have hsum : (∑ x ∈ keys, (excess B x Finset.univ : Rat)) =
      ∑ x ∈ keys, (((B x).card : Rat) - 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [excess, Finset.univ_inter, Nat.cast_sub (Finset.card_pos.mpr (hne x hx)), Nat.cast_one]
  rw [hsum, Finset.sum_sub_distrib]
  simp
  ring

variable [Fintype V] (p : Problem V)

theorem localWeight_keys (π : K → Rat) {L R : Finset V} (hd : Disjoint L R) :
    localWeight p (keyPotential keys B π) L R =
      p.card (L ∪ R) + ∑ x ∈ crossingKeys keys B L R, π x := by
  rw [localWeight, keyPotential_union keys B π hd]
  ring

/-- The shift is identical for all valid plans, independently of `p.Adj`. -/
theorem priced_COut (π : K → Rat) {t : JoinTree V} (ht : IsValidPlan p t) :
    joinSum (fun L R => p.card (L ∪ R) + ∑ x ∈ crossingKeys keys B L R, π x) t =
      COut p t + ∑ x ∈ keys, π x * ((B x).card - 1 : ℕ) := by
  have aux (s : JoinTree V) (hs : s.leaves.Nodup) :
      joinSum (fun L R => p.card (L ∪ R) + ∑ x ∈ crossingKeys keys B L R, π x) s =
        reweightedCost p (keyPotential keys B π) s := by
    induction s with
    | leaf => rfl
    | join l r ihl ihr =>
      have h := List.nodup_append.mp hs
      rw [joinSum, ihl h.1, ihr h.2.1, reweightedCost,
        localWeight_keys keys B p π (children_leafSets_disjoint l r hs)]
      ring
  rw [aux t ht.1.1, reweightedCost_eq, ht.1.2]
  simp [keyPotential, excess]

end JoinOrder.HypergraphPotential

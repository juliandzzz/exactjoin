import JoinOrderNext.BottleneckGadget
import JoinOrderNext.BottleneckFactors
import JoinOrderNext.BottleneckUnaryTree
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Graph topology of the signed bottleneck constructions

The depth certificate bounds the extended graph metric even when the parent
decreases depth by more than one. Off the hub, erasing the parent leaves
only children, so an injective parent map there gives the spider degree bound.
-/

namespace JoinOrder.Bottleneck

open QueryGraph SimpleGraph Finset

namespace TreeData

variable {V : Type*} [Fintype V] [DecidableEq V] (d : TreeData V)

private theorem adj_parent {x : V} (hx : x ≠ d.hub) :
    (queryGraph d.problem).Adj x (d.parent x) :=
  ⟨fun h => (d.desc x hx).ne (congrArg d.depth h.symm), .inl ⟨hx, rfl⟩⟩

theorem hub_edist_le_depth (x : V) :
    (queryGraph d.problem).edist d.hub x ≤ d.depth x := by
  by_cases hx : x = d.hub
  · simp [hx]
  have h := hub_edist_le_depth (d.parent x)
  apply le_trans (SimpleGraph.edist_triangle (v := d.parent x))
  rw [edist_eq_one_iff_adj.mpr (d.adj_parent hx).symm]
  apply le_trans (add_le_add_left h 1)
  exact_mod_cast Nat.succ_le_of_lt (d.desc x hx)
termination_by d.depth x
decreasing_by exact d.desc x hx

theorem radius_le_of_depth_le {n : ℕ} (h : ∀ x, d.depth x ≤ n) :
    (queryGraph d.problem).radius ≤ n := by
  apply radius_le_eccent.trans ((eccent_le_iff d.hub _).mpr ?_)
  exact fun x => (d.hub_edist_le_depth x).trans (ENat.natCast_le_natCast.mpr (h x))

theorem degree_le_two_of_unique_child (x : V) [Fintype ((queryGraph d.problem).neighborSet x)]
    (hx : x ≠ d.hub) (unique : ∀ a b, d.parent a = x → d.parent b = x → a = b) :
    (queryGraph d.problem).degree x ≤ 2 := by
  let N := (queryGraph d.problem).neighborFinset x
  have hp : d.parent x ∈ N := (mem_neighborFinset _ _ _).mpr (d.adj_parent hx)
  have child (y : V) (hy : y ∈ N.erase (d.parent x)) : d.parent y = x := by
    obtain ⟨hn, hy⟩ := mem_erase.mp hy
    rcases ((mem_neighborFinset _ _ _).mp hy).2 with ⟨_, he⟩ | ⟨_, he⟩
    · exact (hn he.symm).elim
    · exact he
  have h : (N.erase (d.parent x)).card ≤ 1 :=
    card_le_one.mpr (fun a ha b hb => unique a b (child a ha) (child b hb))
  rw [← card_neighborFinset_eq_degree, ← card_erase_add_one hp]
  exact Nat.succ_le_succ h

end TreeData

variable {m r : ℕ} (I : X3C m r)

namespace X3C

theorem gadget_radius_le_three : (queryGraph (I.gadget false).problem).radius ≤ 3 := by
  exact_mod_cast (I.gadget false).radius_le_of_depth_le (n := 3) (radius false)

theorem path_radius_le_thirteen : (queryGraph (I.gadget true).problem).radius ≤ 13 := by
  exact_mod_cast (I.gadget true).radius_le_of_depth_le (n := 13) (radius true)

/-- Each bank starts just its first slot. A refund at slot `j` can only
precede a payment at `j + 1` on the same arm. -/
theorem path_child_unique {a b : Vertex m} (hn : parent true a ≠ hub)
    (he : parent true a = parent true b) : a = b := by
  rcases a with _|i|⟨⟨i,s⟩,_|_⟩|(_|_) <;> simp [parent, hub] at hn
  all_goals
    rcases b with _|j|⟨⟨j,t⟩,_|_⟩|(_|_) <;>
      simp [parent, before, hub, u, v, z, gate] at he ⊢
  all_goals
    first
    | exact he
    | split_ifs at he <;> simp_all
  omega

open scoped Classical in
theorem path_nonhub_degree_le_two (x : Vertex m) (hx : x ≠ hub) :
    (queryGraph (I.gadget true).problem).degree x ≤ 2 := by
  apply (I.gadget true).degree_le_two_of_unique_child x hx
  intro a b ha hb
  exact path_child_unique (fun e => hx (ha.symm.trans e)) (ha.trans hb.symm)

end X3C

namespace Unary

variable {R : ℕ}

/-- Equality at a nonhub parent identifies the arm and the predecessor
index. Positive indices are uniquely recovered by adding one. -/
theorem tree_child_unique {a b : Vertex I R} (hn : parent I R a ≠ none)
    (he : parent I R a = parent I R b) : a = b := by
  rcases a with _|⟨a,i⟩
  · exact (hn rfl).elim
  rcases b with _|⟨b,j⟩
  · exact (hn he).elim
  have hi : i.val ≠ 0 := fun h => hn (by simp [parent, h])
  have hj : j.val ≠ 0 := fun h => hn (he.trans (by simp [parent, h]))
  simp only [parent, dite_eq_right hi, dite_eq_right hj, Option.some.injEq] at he
  have hab : a = b := congrArg Sigma.fst he
  subst b
  have hsub : i.val - 1 = j.val - 1 := congrArg (fun s => s.2.val) he
  have hij : i = j := Fin.ext (by omega)
  rw [hij]

open scoped Classical in
theorem tree_nonhub_degree_le_two (R : ℕ) (x : Vertex I R) (hx : x ≠ none) :
    (queryGraph (tree I R).problem).degree x ≤ 2 := by
  apply (tree I R).degree_le_two_of_unique_child x hx
  intro a b ha hb
  exact tree_child_unique I (fun e => hx (ha.symm.trans e)) (ha.trans hb.symm)

end Unary

end JoinOrder.Bottleneck

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Multiplicity products

A homogeneous fiber contributes a power of its common factor. For a heterogeneous
fiber the sorted prefix product is realized by a prefix of distinct vertices,
not by a set of distinct weights.
-/

namespace JoinOrder

open Finset

variable {R C : Type*}

theorem prod_fiber_powers [Fintype C] [DecidableEq C] (S : Finset R) (color : R → C)
    (q : R → Rat) (w : C → Rat) (hq : ∀ i ∈ S, q i = w (color i)) :
    (∏ c, w c ^ #{i ∈ S | color i = c}) = ∏ i ∈ S, q i := by
  rw [← prod_fiberwise S color q]
  refine prod_congr rfl fun c _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hiS, hic⟩ := mem_filter.mp hi
  rw [hq i hiS, hic]

theorem prod_sorted_prefix [DecidableEq R] (q : R → Rat) (S : Finset R) (n : ℕ) :
    (∏ i ∈ ((S.toList.mergeSort fun u v => decide (q u ≤ q v)).take n).toFinset, q i) =
      (((S.val.map q).sort (· ≤ ·)).take n).prod := by
  have hn := List.nodup_mergeSort (le := fun u v => decide (q u ≤ q v)) |>.mpr (nodup_toList S)
  rw [List.prod_toFinset q (hn.sublist (List.take_sublist _ _)), List.map_take,
    ← coe_toList, Multiset.map_coe, Multiset.coe_sort]
  congr 2
  exact List.map_mergeSort fun _ _ _ _ => rfl

end JoinOrder

import JoinOrderNext.BottleneckConstruct
import JoinOrderNext.BottleneckDecode
import JoinOrderNext.BottleneckUnaryConstruct
import JoinOrderNext.BottleneckUnarySound
import JoinOrderNext.BottleneckFactors

/-! Exact X3C reductions for the root-inclusive and proper decision problems.
The source language is the existence of an exact cover of a sorted triple table.
These are combinatorial reductions, not a formalization of a complexity machine. -/

namespace JoinOrder.Bottleneck

open Finset QueryGraph

variable {m r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The different endpoint formulations of the same zero-cap reduction. -/
structure Gap (I : X3C m r) (d : TreeData V) : Prop where
  decision : (∃ A, I.Cover A) ↔ ∃ t, IsValidPlan d.problem t ∧ Within d.weight 0 t
  price : (∃ A, I.Cover A) ↔ ∃ t, IsValidPlan d.problem t ∧ BottleneckCost d.problem t ≤ 1
  proper : (∃ A, I.Cover A) ↔ ∃ t, IsValidPlan d.problem t ∧
    ∀ l r, ProperSubtree (.join l r) t → d.weight (JoinTree.join l r).leafSet ≤ 0
  no : (¬∃ A, I.Cover A) → ∀ t, IsValidPlan d.problem t →
    ∃ l r, ProperSubtree (.join l r) t ∧ 1 ≤ d.weight (JoinTree.join l r).leafSet ∧
      2 ≤ d.problem.card (JoinTree.join l r).leafSet

private theorem mkGap {I : X3C m r} {d : TreeData V} (root : d.weight univ ≤ 0)
    (yes : ∀ A, I.Cover A → d.Fits univ) (decode : d.Fits univ → ∃ A, I.Cover A) : Gap I d := by
  have decision : (∃ A, I.Cover A) ↔ ∃ t, IsValidPlan d.problem t ∧ Within d.weight 0 t := by
    simp only [← on_univ_iff_valid]
    exact ⟨fun ⟨A,h⟩ => yes A h,decode⟩
  have no : (¬∃ A, I.Cover A) → ∀ t, IsValidPlan d.problem t →
      ∃ l r, ProperSubtree (.join l r) t ∧ 1 ≤ d.weight (JoinTree.join l r).leafSet ∧
        2 ≤ d.problem.card (JoinTree.join l r).leafSet := by
    intro hn t ht
    obtain ⟨l,r,hs,hb⟩ := not_within_gap (w := d.weight) (B := 0) (t := t)
      (fun hw => hn (decision.mpr ⟨t,ht,hw⟩))
    refine ⟨l,r,?_,hb,?_⟩
    · cases hs with
      | refl => rw [ht.1.2] at hb; omega
      | left h => exact Or.inl h
      | right h => exact Or.inr h
    · have h := zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb
      rw [zero_add,zpow_one] at h
      exact h
  refine ⟨decision,?_,?_,no⟩
  · rw [decision]
    have eq (t) := dyadic_iff d.problem d.weight (fun _ => rfl) 0 t
    simp only [zpow_zero] at eq
    simp only [eq]
  · constructor
    · intro hy
      obtain ⟨t,ht,hw⟩ := decision.mp hy
      refine ⟨t,ht,fun l r hs => (within_iff_subtree ..).mp hw l r ?_⟩
      cases t with
      | leaf => exact False.elim hs
      | join _ _ => exact Or.elim hs Subtree.left Subtree.right
    · rintro ⟨t,ht,hb⟩
      by_contra hn
      obtain ⟨l,r,hs,hc,-⟩ := no hn t ht
      exact (show ¬(1:ℤ) ≤ 0 by decide) (hc.trans (hb _ _ hs))

/-- `false`: radius three. `true`: spider with at most thirteen edges per arm. -/
theorem X3C.reduction (I : X3C m r) (path : Bool) : Gap I (I.gadget path) :=
  mkGap (I.full_weight path).le (fun _ h => h.run.fits path) X3C.cover_of_fits

/-- `R = 1` is the unbuffered signed-weight-three reduction. Amplification with
any positive repetition preserves the equivalence and the integer gap. -/
theorem Unary.reduction (I : X3C m r) {R : ℕ} (hR : 0 < R) : Gap I (Unary.tree I R) := by
  refine mkGap (by rw [Unary.full_weight]; omega)
    (fun _ h => (Unary.compile hR h.run).fits) ?_
  intro good
  obtain ⟨tr⟩ := Unary.sound I hR good
  exact tr.decode

namespace TreeData

/-- The parent table suffices for checking a crossing; no edge oracle or
certificate of a chosen normal form is part of the proof object. -/
private def checks (d : TreeData V) (B : ℤ) : JoinTree V → Bool
  | .leaf _ => true
  | .join l r =>
    (l.leaves.any fun x => r.leaves.any fun y =>
      decide ((x ≠ d.hub ∧ d.parent x = y) ∨ (y ≠ d.hub ∧ d.parent y = x))) &&
    decide (d.weight (l.leafSet ∪ r.leafSet) ≤ B) && checks d B l && checks d B r

def verify (d : TreeData V) (B : ℤ) (t : JoinTree V) : Bool :=
  decide (t.leaves.Nodup ∧ t.leafSet = univ) && checks d B t

theorem verify_iff (d : TreeData V) (B : ℤ) (t : JoinTree V) :
    d.verify B t = true ↔ IsValidPlan d.problem t ∧ Within d.weight B t := by
  have h : checks d B t = true ↔ NoCrossProducts d.problem t ∧ Within d.weight B t := by
    induction t with
    | leaf => simp [checks,NoCrossProducts,Within]
    | join l r il ir =>
      simp only [checks, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, il, ir,
        Within, NoCrossProducts, JoinTree.leafSet_join, HasCrossingEdge, CrossAdj,
        problem]
      simp only [JoinTree.leafSet,List.mem_toFinset]
      exact ⟨fun ⟨⟨⟨e,b⟩,hl,bl⟩,hr,br⟩ => ⟨⟨e,hl,hr⟩,b,bl,br⟩,
        fun ⟨⟨e,hl,hr⟩,b,bl,br⟩ => ⟨⟨⟨e,b⟩,hl,bl⟩,hr,br⟩⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,h,IsValidPlan,IsFullPlan,and_assoc]

/-- Full scan budget of all left-by-right adjacency tests; short-circuiting
may terminate earlier. Each unordered leaf pair meets at one lowest join. -/
def pairBudget : JoinTree V → ℕ
  | .leaf _ => 0
  | .join l r => l.leaves.length * r.leaves.length + pairBudget l + pairBudget r

theorem certificate_size (d : TreeData V) {t : JoinTree V} {B : ℤ}
    (h : d.verify B t = true) :
    let n := Fintype.card V
    t.leaves.length = n ∧ (ExcessPrefix.internalSupports t).length + 1 = n ∧
      2 * pairBudget t + n = n^2 := by
  have ht := ((d.verify_iff B t).mp h).1
  have hn : t.leaves.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup ht.1.1]
    change t.leafSet.card = _
    rw [ht.1.2,card_univ]
  refine ⟨hn,?_,?_⟩
  · simpa only [FixedSmoothedRange.Index,Fintype.card_fin] using FixedSmoothedRange.index_count ht
  · rw [← hn]
    clear h ht hn
    induction t with
    | leaf => simp [pairBudget]
    | join l r il ir =>
      rw [JoinTree.leaves_join,List.length_append,pairBudget]
      nlinarith

/-- A uniform magnitude bound on all intermediate log values, including
the arithmetic used on private operands. -/
theorem support_bound (d : TreeData V) {K : ℤ} (hK : 0 ≤ K)
    (hv : ∀ x, |d.base x| ≤ K) (he : ∀ x, |d.q x - d.base x| ≤ K) (S : Finset V) :
    |d.weight S| ≤ (Fintype.card V:ℤ) * (2*K) := by
  unfold weight
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_card_nsmul _ _ (2*K) ?_).trans ?_
  · intro x _
    have a := abs_le.mp (hv x)
    have b := abs_le.mp (he x)
    split <;> rw [abs_le] <;> omega
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (by omega)

end TreeData

end JoinOrder.Bottleneck

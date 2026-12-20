import JoinOrderNext.BottleneckLabels
import JoinOrderNext.BottleneckMoves
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Construct a full run by launching the cover, opening the gate, paying
in decreasing label order, and appending the remaining full arms. -/

namespace JoinOrder.Bottleneck.X3C

open Finset

variable {m r : ℕ} {I : X3C m r} {A : Finset (Fin m)}

/-- Each arm lists its complementary labels in descending order. -/
theorem label_anti (I : X3C m r) (a : Fin m) : StrictAnti (fun j => I.label (a,j)) := by
  intro i j hij
  unfold label
  dsimp only
  split <;> split
  · rename_i hj hi
    have := I.sorted a (show (⟨i.val, hi⟩ : Fin 3) < ⟨j.val, hj⟩ from hij)
    omega
  · omega
  · omega
  · have := I.sorted a (show (⟨5-j.val, by omega⟩ : Fin 3) < ⟨5-i.val, by omega⟩ by
      change 5 - j.val < 5 - i.val
      omega)
    omega

private theorem Cover.label_inj (h : I.Cover A) :
    Set.InjOn I.label ↑(A ×ˢ (univ : Finset (Fin 6))) := by
  rintro ⟨a, i⟩ ha ⟨b, j⟩ hb heq
  have same (p q : Fin 3) (hpq : I.x a p = I.x b q) : a = b := by
    have huniq : (a, p) = (b, q) := (h.2 (I.x b q)).unique
      ⟨(mem_product.mp ha).1, hpq⟩ ⟨(mem_product.mp hb).1, rfl⟩
    exact congrArg Prod.fst huniq
  have hab : a = b := by
    unfold label at heq
    dsimp only at heq
    split at heq <;> split at heq
    · exact same ⟨i.val, by assumption⟩ ⟨j.val, by assumption⟩ (by omega)
    · omega
    · omega
    · exact same ⟨5-i.val, by omega⟩ ⟨5-j.val, by omega⟩ (by omega)
  subst b
  exact Prod.ext rfl ((I.label_anti a).injective heq)

private theorem launch_empty (I : X3C m r) (S : Finset (Fin m)) : I.Run S ∅ false := by
  induction S using Finset.induction_on with
  | empty => exact .start
  | insert a S ha ih =>
    refine ih.launch a ha (by simp) ?_
    simp [balance]

/-- In a prefix closed under larger labels, the minimum label can be paid last.
Injectivity bounds the length of the prefix by the number of labels at least that large. -/
private theorem Cover.payments (h : I.Cover A) (T : Finset (Fin m × Fin 6))
    (hsub : T ⊆ A ×ˢ univ)
    (hup : ∀ e ∈ T, ∀ f ∈ A ×ˢ univ, I.label e < I.label f → f ∈ T) :
    I.Run A T true := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with rfl | hne
    · exact (launch_empty I A).gate (by simp [balance, h.1])
    obtain ⟨e, he, hmin⟩ := T.exists_min_image I.label hne
    have hactive := (mem_product.mp (hsub he)).1
    have earlier (g) (hg : g ∈ T) (f) (hf : f ∈ A ×ˢ univ) (hgf : I.label g < I.label f) :
        f ∈ T.erase e := by
      refine mem_erase.mpr ⟨?_, hup g hg f hf hgf⟩
      rintro rfl
      exact (hmin g hg).not_gt hgf
    have prev := ih (T.erase e) (erase_ssubset he) ((erase_subset _ _).trans hsub)
      (fun g hg => earlier g (mem_erase.mp hg).2)
    rw [← insert_erase he]
    refine prev.pay e (notMem_erase _ _) hactive ?_ ?_
    · intro j hj
      exact earlier e he (e.1, j) (mem_product.mpr ⟨hactive, mem_univ _⟩)
        (I.label_anti e.1 hj)
    · have hcount : T.card ≤ (Ico (I.label e) (6*r)).card :=
        card_le_card_of_injOn I.label (fun f hf => mem_Ico.mpr ⟨hmin f hf, I.label_lt f⟩)
          (fun f hf g hg => h.label_inj (hsub hf) (hsub hg))
      rw [Nat.card_Ico] at hcount
      have herase := card_erase_add_one he
      have hm := I.hm
      simp only [balance, ite_true, h.1]
      omega

/-- Each remaining arm consumes five units. Before appending it there is
at least one vacant position, so the resulting balance is still nonpositive. -/
private theorem append_private (h : I.Run A (A ×ˢ univ) true) (S : Finset (Fin m))
    (hsub : A ⊆ S) : I.Run S (S ×ˢ univ) true := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S ⊆ A
    · rwa [Subset.antisymm hs hsub]
    obtain ⟨a, ha, hna⟩ := not_subset.mp hs
    have prev := ih (S.erase a) (erase_ssubset ha) (by
      intro b hb
      exact mem_erase.mpr ⟨fun hba => hna (hba ▸ hb), hsub hb⟩)
    have hcap : balance (S.erase a) (S.erase a ×ˢ univ) true + 5 ≤ 0 := by
      have hcard := card_le_univ S
      rw [Fintype.card_fin] at hcard
      have herase := card_erase_add_one ha
      simp only [balance, ite_true, card_product, card_univ, Fintype.card_fin]
      omega
    simpa only [← union_product, union_singleton, insert_erase ha] using
      prev.privateArm a (notMem_erase _ _) (fun f hf => (mem_product.mp hf).1) hcap

/-- An exact cover yields a complete schedule satisfying every move cap. -/
theorem Cover.run (h : I.Cover A) : I.Run univ univ true := by
  have paid := h.payments (A ×ˢ univ) (Subset.refl _) (fun _ _ _ hf _ => hf)
  simpa only [univ_product_univ] using append_private paid univ (subset_univ A)

end JoinOrder.Bottleneck.X3C

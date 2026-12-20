import JoinOrderNext.H3Charges

/-! # Optimal delivery and deferred-option orders

Both comparisons use the same affine exchange: placing `i` before `j` costs
`c i + t i * c j` per unit input, and leaves the same product for the suffix.
Deliveries bundle the private multipliers on one arm. Deferred options share
the product of all private multipliers as their initial input.
-/

namespace JoinOrder.H3.Input
open Finset
open scoped Classical
noncomputable section

section Exchange

variable {ι α β : Type} [LinearOrder α] [LinearOrder β]
variable (c t : ι → ℚ)

private def charge (s : Finset ι) (r : ι → α) : ℚ :=
  ∑ j ∈ s, c j * ∏ k ∈ s with r k < r j, t k

private lemma charge_first (s : Finset ι) (r : ι → α) (i : ι) (hi : i ∉ s)
    (first : ∀ j ∈ s, r i < r j) :
    charge c t (insert i s) r = c i + t i * charge c t s r := by
  have none : (insert i s).filter (fun k => r k < r i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact lt_irrefl _
    · exact (first k hk).not_gt
  unfold charge
  rw [sum_insert hi, none, prod_empty, mul_one, mul_sum]
  refine congrArg (c i + ·) (sum_congr rfl fun j hj => ?_)
  rw [filter_insert, ite_eq_left (first j hj), prod_insert (by simp [hi]), mul_left_comm]

/-- Move a preferred job to the front by crossing the jobs before it, one by one. -/
private lemma charge_front (ht : ∀ i, 0 ≤ t i) (s : Finset ι) (r : ι → α) (i : ι)
    (hi : i ∉ s) (hr : Set.InjOn r ↑(insert i s))
    (prefer : ∀ j ∈ s, c i + t i * c j ≤ c j + t j * c i) :
    c i + t i * charge c t s r ≤ charge c t (insert i s) r := by
  induction s using induction_on_min_value r with
  | empty => rw [charge_first c t ∅ r i hi (by simp)]
  | insert j s hj hmin ih =>
    have hne : r i ≠ r j := hr.ne (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) (fun e => hi (mem_insert.mpr (.inl e)))
    rcases hne.lt_or_gt with hij | hij
    · rw [charge_first c t _ r i hi]
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact hij
      · exact hij.trans_le (hmin k hk)
    · have hfirst : ∀ k ∈ s, r j < r k := by
        intro k hk
        exact (hmin k hk).lt_of_ne (hr.ne (mem_insert_of_mem (mem_insert_self _ _))
          (mem_insert_of_mem (mem_insert_of_mem hk)) (fun e => hj (e ▸ hk)))
      have hstep := ih (fun h => hi (mem_insert_of_mem h))
        (hr.mono (coe_subset.mpr (insert_subset_insert i (subset_insert j s))))
        (fun k hk => prefer k (mem_insert_of_mem hk))
      have hj' : j ∉ insert i s := by simp [hj, ne_of_apply_ne r hij.ne]
      have hfirst' : ∀ k ∈ insert i s, r j < r k := by
        simpa only [forall_mem_insert, hij, true_and] using hfirst
      rw [charge_first c t s r j hj hfirst, insert_comm i j,
        charge_first c t _ r j hj' hfirst']
      linarith only [prefer j (mem_insert_self _ _), mul_le_mul_of_nonneg_left hstep (ht j)]

private lemma charge_min (ht : ∀ i, 0 ≤ t i) (s : Finset ι) (d : ι → α) (r : ι → β)
    (hd : Function.Injective d) (hr : Set.InjOn r ↑s)
    (prefer : ∀ i j, d i < d j → c i + t i * c j ≤ c j + t j * c i) :
    charge c t s d ≤ charge c t s r := by
  induction s using induction_on_min_value d with
  | empty => simp [charge]
  | insert i s hi hmin ih =>
    have first : ∀ j ∈ s, d i < d j := fun j hj =>
      (hmin j hj).lt_of_ne (hd.ne fun e => hi (e ▸ hj))
    rw [charge_first c t s d i hi first]
    refine le_trans ?_ (charge_front c t ht s r i hi hr fun j hj => prefer i j (first j hj))
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (ih (hr.mono (coe_subset.mpr (subset_insert i s)))) (ht i)) _

end Exchange

variable {n : ℕ} (p : Input n)

private lemma scale_lower (h : p.Bounds) (hp : p.Products) (s : Finset (J n)) :
    99 / 100 ≤ p.scale s :=
  le_trans (by linarith only [h.tiny]) (hp.lower s)

private lemma mu_nonneg : ∀ a : Arm, 0 ≤ mu a := by decide +kernel

private lemma mu_gap : ∀ a b : Arm, a < b → mu a ≤ mu b * (99 / 100) := by
  decide +kernel

private lemma hub_base : ∀ a : Arm, 64 * (∏ b ∈ univ with b ≤ a, mu b) = hubPay a := by
  decide +kernel

private def deliveryFactor (z : Mask n) (a : Arm) : ℚ := mu a * p.scale (onArm z a)

private lemma delivery_prod (z : Mask n) (s : Finset Arm) :
    ∏ a ∈ s, p.deliveryFactor z a =
      (∏ a ∈ s, mu a) * p.scale (univ.filter fun k => k.2 ∈ s ∧ z k = true) := by
  unfold deliveryFactor
  rw [prod_mul_distrib]
  refine congrArg ((∏ a ∈ s, mu a) * ·) ?_
  simpa only [scale, onArm, filter_filter, and_comm] using
    prod_fiberwise_eq_prod_filter (univ.filter fun k => z k = true) s Prod.snd p.t

private lemma delivery_charge {α : Type} [LinearOrder α] (z : Mask n)
    (r : Arm → α) (hr : Function.Injective r) :
    (∑ a, (64 * ∏ b ∈ univ with r b ≤ r a, mu b) *
      p.scale (univ.filter fun k => r k.2 ≤ r a ∧ z k = true)) =
    64 * charge (p.deliveryFactor z) (p.deliveryFactor z) univ r := by
  rw [charge, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hprefix : (univ.filter fun b => r b ≤ r a) =
      insert a (univ.filter fun b => r b < r a) := by
    ext b
    simp [le_iff_eq_or_lt, hr.eq_iff]
  rw [← prod_insert (show a ∉ univ.filter (fun b => r b < r a) by simp),
    ← hprefix, delivery_prod, ← mul_assoc]
  simp only [mem_filter, mem_univ, true_and]

private lemma deliveries_le (h : p.Bounds) (hp : p.Products)
    (z : Mask n) (r : Arm → ℕ) (hr : Function.Injective r) :
    (∑ a, p.deliveryPay z a) ≤ ∑ a, p.hubCost z r a := by
  have base : (∑ a, p.deliveryPay z a) =
      64 * charge (p.deliveryFactor z) (p.deliveryFactor z) univ id := by
    simpa only [id_eq, hub_base, deliveryPay, hubPrior] using
      p.delivery_charge z id Function.injective_id
  have pos : ∀ a, 0 ≤ p.deliveryFactor z a := fun a =>
    mul_nonneg (mu_nonneg a) ((by norm_num : (0 : ℚ) ≤ 99 / 100).trans
      (p.scale_lower h hp _))
  unfold hubCost
  rw [base, delivery_charge p z r hr]
  refine mul_le_mul_of_nonneg_left (charge_min _ _ pos _ _ _ Function.injective_id
    hr.injOn ?_) (by norm_num)
  intro a b hab
  rw [mul_comm (p.deliveryFactor z b)]
  refine add_le_add_left ?_ _
  exact (mul_le_of_le_one_right (mu_nonneg a) (hp.upper _)).trans <|
    (mu_gap a b hab).trans <| mul_le_mul_of_nonneg_left (p.scale_lower h hp _) (mu_nonneg b)

/-- Factor the private options out of every deferred prefix. The rank function
on the right is consulted only for deferred jobs. -/
private lemma option_charge {α : Type} [LinearOrder α] (z : Mask n) (r : J n → α) :
    (∑ j, if z j then p.c j * p.anchorPay z j
      else p.c j * p.scale (univ.filter fun k => z k = true ∨ r k < r j)) =
    (∑ j ∈ univ with z j = true, p.c j * p.anchorPay z j) +
      p.scale (univ.filter fun k => z k = true) *
        charge p.c p.t (univ.filter fun k => z k = false) r := by
  rw [← sum_filter_add_sum_filter_not _ (fun j => z j = true), charge, mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ hj => ite_eq_left (mem_filter.mp hj).2
  · simp only [Bool.not_eq_true]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (by simp [(mem_filter.mp hj).2]), mul_left_comm (p.scale _)]
    refine congrArg (p.c j * ·) ?_
    unfold scale
    rw [← prod_filter_mul_prod_filter_not _ (fun k => z k = true)]
    apply congrArg₂ (· * ·) <;> apply prod_congr _ (fun _ _ => rfl) <;> ext k <;>
      cases hz : z k <;> simp [hz]

private lemma deferred_le (h : p.Bounds) (hp : p.Products) (z : Mask n)
    (r : J n → ℕ) (hr : Set.InjOn r {j | z j = false}) :
    (∑ j, p.optionPay z j) ≤ ∑ j, p.optCost z r j := by
  let d := fun j : J n => OrderDual.toDual (key j)
  have hd : Function.Injective d := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    change 3 * i.val + a.val = 3 * j.val + b.val at he
    have heq : i = j := by omega
    subst j
    rw [show a = b from Fin.ext (Nat.add_left_cancel he)]
  have ht : ∀ j, 0 ≤ p.t j := fun j => le_trans (by norm_num) (h.t j).1.le
  have hc : ∀ j, 0 < p.c j := fun j => lt_of_lt_of_le (by norm_num) (h.c j)
  refine (p.option_charge z d).trans_le (le_trans ?_ (p.option_charge z r).symm.le)
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (le_trans (by norm_num) (p.scale_lower h hp _))) _
  refine charge_min _ _ ht _ _ _ hd (hr.mono fun _ hk => (mem_filter.mp hk).2) ?_
  intro i j hij
  have hcmp := (div_lt_div_iff₀ (hc j) (hc i)).mp (h.rank j i hij)
  unfold t
  linarith only [mul_lt_mul_of_pos_left hcmp h.eps]

/-- Increasing arm order and decreasing deferred keys jointly minimize the ranked charges. -/
theorem ranked {n : ℕ} [NeZero n] (p : Input n) (h : p.Bounds) (hp : p.Products) : p.Ranked :=
  ⟨p.deliveries_le h hp, p.deferred_le h hp⟩

end
end JoinOrder.H3.Input

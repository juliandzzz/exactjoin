module

public import JoinOrderNext.SubcubicTTN.Model
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

/-! Directed messages with virtual children. A multiset forgets their order,
but each derivation of `Eval` routes every occurrence to a specific socket. -/

namespace JoinOrder.SubcubicTTN

open Multiset

inductive Eval : Limb → Multiset ℕ → ℕ → Prop
  | hole (x : ℕ) : Eval .hole (x ::ₘ 0) x
  | tip : Eval .tip 0 0
  | path {t m r} : Eval t m r → Eval (.path t) m r
  | fork {s t m n x y} : Eval s m x → Eval t n y → Eval (.fork s t) (m + n) (reg x y)

variable {s t : Limb} {m n : Multiset ℕ} {x y r k : ℕ}

theorem reg_le (hx : x ≤ k) (hy : y < k) : reg x y ≤ k := by
  unfold reg; split <;> omega

theorem Eval.card (e : Eval t m r) : m.card = t.holes := by
  induction e <;> simp [Limb.holes, *]

theorem Limb.eval (ht : t.holes = 0) : Eval t 0 t.rank := by
  induction t with
  | hole => simp [holes] at ht
  | tip => exact .tip
  | path _ ih => exact .path (ih ht)
  | fork s t ihLeft ihRight =>
    simp only [holes, Nat.add_eq_zero_iff] at ht
    simpa [rank] using Eval.fork (ihLeft ht.1) (ihRight ht.2)

theorem split_cons (h : x ::ₘ m = s₁ + s₂) :
    (∃ n, s₁ = x ::ₘ n ∧ m = n + s₂) ∨ (∃ n, s₂ = x ::ₘ n ∧ m = s₁ + n) := by
  have hx : x ∈ s₁ + s₂ := h ▸ mem_cons_self x m
  rcases mem_add.mp hx with hx | hx
  · obtain ⟨n, rfl⟩ := exists_cons_of_mem hx
    exact .inl ⟨n, rfl, (cons_inj_right x).mp (h.trans (cons_add ..))⟩
  · obtain ⟨n, rfl⟩ := exists_cons_of_mem hx
    exact .inr ⟨n, rfl, (cons_inj_right x).mp (h.trans (add_cons ..))⟩

/-- Erase one virtual child. Its restoration up to k cannot exceed k
if the erased message was strictly below k: off-path siblings all stay below k. -/
theorem Eval.erase (e : Eval t (x ::ₘ m) r) :
    ∃ r₀, Eval t (0 ::ₘ m) r₀ ∧ ∀ k, r₀ < k → x ≤ k → r ≤ k := by
  generalize he : x ::ₘ m = a at e
  induction e generalizing m with
  | hole y =>
    have : m = 0 := by simpa using congrArg Multiset.card he
    subst m
    have h := (cons_inj_left _).mp he
    exact ⟨0, .hole _, fun _ _ hle => h ▸ hle⟩
  | tip => simp at he
  | path _ ih =>
    obtain ⟨z, hz, hh⟩ := ih he
    exact ⟨z, .path hz, hh⟩
  | @fork s t a b u v es et ihLeft ihRight =>
    rcases split_cons he with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · obtain ⟨z, hz, hh⟩ := ihLeft (m := n) rfl
      refine ⟨reg z v, by rw [← cons_add]; exact .fork hz et, ?_⟩
      intro k hk hx
      have h : z < k ∧ v < k := by unfold reg at hk; split at hk <;> omega
      exact reg_le (hh k h.1 hx) h.2
    · obtain ⟨z, hz, hh⟩ := ihRight (m := n) rfl
      refine ⟨reg u z, by rw [← add_cons]; exact .fork es hz, ?_⟩
      intro k hk hx
      have h : z < k ∧ u < k := by unfold reg at hk; split at hk <;> omega
      rw [reg_comm]
      exact reg_le (hh k h.1 hx) h.2

/-- Cut a message derivation at the joining edge, exposing the connector rank. -/
theorem Eval.split (c : Ctx) (e : Eval (c.fill t) m r) :
    ∃ a b x, m = a + b ∧ Eval (c.fill .hole) (x ::ₘ a) r ∧ Eval t b x := by
  induction c generalizing m r with
  | here => exact ⟨0, m, r, (zero_add _).symm, .hole _, e⟩
  | path c ih =>
    cases e with
    | path e =>
      obtain ⟨a, b, x, h, ha, hb⟩ := ih e
      exact ⟨a, b, x, h, .path ha, hb⟩
  | left c s ih =>
    cases e with
    | @fork _ _ l n u v el en =>
      obtain ⟨a, b, x, rfl, ha, hb⟩ := ih el
      refine ⟨a + n, b, x, by ac_rfl, ?_, hb⟩
      rw [← cons_add]; exact .fork ha en
  | right s c ih =>
    cases e with
    | @fork _ _ l n u v el en =>
      obtain ⟨a, b, x, rfl, ha, hb⟩ := ih en
      refine ⟨l + a, b, x, by ac_rfl, ?_, hb⟩
      rw [← add_cons]; exact .fork el ha

end JoinOrder.SubcubicTTN

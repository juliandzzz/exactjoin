module

public import JoinOrderNext.SubcubicTTN.Grants
public import JoinOrderNext.SubcubicTTN.Bills

@[expose] public section

/-! Ranked continuations. We use open budgets `p < L + d*(w+1)`. This
slightly stronger formulation also handles the non-divisible final bill. -/

namespace JoinOrder.SubcubicTTN

open Multiset

variable {d w v k p q x r : ℕ} {a t : Limb} {m n : Multiset ℕ}

def Extends (d : ℕ) (t : Limb) (p : ℕ) : Prop :=
  ∀ {w m r}, p < L d + d*(w+1) → Eval t m r → Fits d w m → r ≤ K d w

/-- Shift to a smaller cap, allowing one exceptional grant. -/
private theorem Extends.exceptional (ih : Extends d t p) (hd : 2 ≤ d)
    (hp : p < L d + d*(v+1)) (hw : w-d ≤ v) (hg : grant d w ≤ k)
    (hk : K d v < k) (e : Eval t m r) (f : Fits d w m) : r ≤ k := by
  cases f with
  | empty => exact (ih hp e .empty).trans hk.le
  | cons hx hf =>
    obtain ⟨z, hz, restore⟩ := e.erase
    exact restore k (lt_of_le_of_lt (ih hp hz (hf.mono hd hw).zero) hk) (hx.trans hg)

private theorem fork_eval (e : Eval (.fork .hole .hole) (x ::ₘ m) r) :
    ∃ y ∈ m, r = reg x y := by
  generalize he : x ::ₘ m = a at e
  cases e with
  | @fork _ _ _ _ u v ea eb =>
    cases ea with
    | hole =>
      cases eb with
      | hole =>
        simp only [cons_add, zero_add] at he
        rw [cons_eq_cons] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨_, s, rfl, hs⟩
        · exact ⟨v, by simp, rfl⟩
        · have hv : v = x := by
            have : x ∈ v ::ₘ (0 : Multiset ℕ) := by rw [hs]; simp
            simpa [eq_comm] using this
          exact ⟨u, by simp, by rw [hv, reg_comm]⟩

/-- Low-budget fragments without a fork can only pass a message through. -/
private def Copies (t : Limb) : Prop :=
  ∀ {m r}, Eval t m r → r = 0 ∨ r ∈ m

private theorem Copies.fill {c : Ctx} (ha : Copies (c.fill .hole)) (ht : Copies t) :
    Copies (c.fill t) := by
  intro m r e
  obtain ⟨u, v, y, rfl, ea, et⟩ := e.split c
  rcases ha ea with h | h
  · exact .inl h
  rcases mem_cons.mp h with rfl | h
  · exact (ht et).imp_right fun hy => mem_add.mpr (.inr hy)
  · exact .inr (mem_add.mpr (.inl h))

-- Charge the suspended parent fragment to the first continuation slot of the other side.
private theorem parent_first (hd : 2 ≤ d) (iha : Extends d a p) (iht : Extends d t q)
    (hp : p < L d + d*(w+1)) (hq : d*(d*a.holes) + q < L d + d*(w+1))
    (hc : w < d*a.holes → Copies t)
    (ea : Eval a (x ::ₘ m) r) (et : Eval t n x) (h : Fits d w (m+n)) :
    r ≤ K d w := by
  obtain ⟨i, hi, hn, hh⟩ := h.compress hd
  refine iha hp ea (hh x ?_)
  by_cases hw : d*a.holes ≤ w
  · have hi₁ : i+1 ≤ a.holes := by
      have := ea.card; rw [card_cons] at this; omega
    have hi₂ : d*i + d ≤ d*a.holes := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left d hi₁
    have hw₁ : d ≤ w-d*i := by omega
    have hq₁ : q < L d + d*(w-d*i-d+1) := by
      have he : d*(w+1) = d*(d*i+d) + d*(w-d*i-d+1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have := Nat.mul_le_mul_left d hi₂
      omega
    exact iht.exceptional hd hq₁ le_rfl le_rfl (grant_shift hd hw₁) et hn
  · rcases hc (Nat.lt_of_not_ge hw) et with rfl | hx
    · exact Nat.zero_le _
    · exact hn.bound hd hx

-- Erase the connector. At a capacity jump one extra grant may be erased; otherwise
-- the last local bill forces all external grants to be unchanged by the hold.
private theorem parent_second (hd : 2 ≤ d) (iha : Extends d a p) (iht : Extends d t q)
    (hp : d + p < L d + d*(w+1)) (hq : q < L d + d*(w+1))
    (hc : a ≠ .fork .hole .hole → p < L d → Copies a)
    (hb : a ≠ .fork .hole .hole → ∀ i, i+2 ≤ a.holes → L d + d*(b d + d*i) ≤ p)
    (ea : Eval a (x ::ₘ m) r) (et : Eval t n x) (h : Fits d w (m+n)) :
    r ≤ K d w := by
  have hm := h.restrict hd
  have hx := iht hq et ((add_comm m n ▸ h : Fits d w (n+m)).restrict hd)
  by_cases hf : a = .fork .hole .hole
  · subst a
    obtain ⟨y, hy, rfl⟩ := fork_eval ea
    exact reg_le hx (lt_of_le_of_lt (hm.bound hd hy) (grant_lt hd))
  obtain ⟨z, hz, restore⟩ := ea.erase
  refine restore _ ?_ hx
  cases w with
  | zero =>
    have hp₀ : p < L d := by rw [Nat.mul_one] at hp; omega
    rcases hc hf hp₀ hz with rfl | hmem
    · exact K_pos hd
    rcases mem_cons.mp hmem with rfl | hmem
    · exact K_pos hd
    · exact lt_of_le_of_lt (hm.bound hd hmem) (grant_lt hd)
  | succ v =>
    have hp₀ : p < L d + d*(v+1) := by rw [Nat.mul_succ d (v+1)] at hp; omega
    have hk := K_step (w := v) hd
    by_cases hj : K d (v+1) = K d v + 1
    · have hfit : Fits d v m := by
        apply hm.transport
        intro i hi
        have he := ea.card
        rw [card_cons] at he
        have hbill := hb hf i (by omega)
        have hi₀ : b d + d*i ≤ v := by
          by_contra! hne
          have := Nat.mul_le_mul_left d (show v+1 ≤ b d + d*i by omega)
          omega
        exact (grant_same hd hj hi₀).le
      exact lt_of_le_of_lt (iha hp₀ hz hfit.zero) hk
    · have hg := grant_lt (w := v+1) hd
      have := iha.exceptional (k := K d (v+1)-1) hd hp₀ (w := v+1)
        (by omega) (by omega) (by omega) hz hm.zero
      omega

private theorem below_peak (x y z p q : ℕ) :
    p ≤ peak x y z p q ∧ q ≤ peak x y z p q ∧ x+y+z ≤ peak x y z p q := by
  unfold peak; omega

/-- A cubic singleton may itself cost less than L, but its first join cannot. -/
private theorem Plan.cheap (h : Plan d t p) (hd : 2 ≤ d) (hp : p < L d)
    (hf : t ≠ .fork .hole .hole) : Copies t := by
  induction h with
  | tip => intro _ _ e; cases e; exact .inl rfl
  | path =>
    intro _ _ e
    cases e with
    | path e => cases e; exact .inr (mem_cons_self ..)
  | fork => exact (hf rfl).elim
  | @join c t p q ha ht iha iht =>
    unfold merge at hp
    obtain ⟨hl, hr, hb⟩ := below_peak (d^((c.fill .hole).holes+1)) (d^(t.holes+1))
      (d^((c.fill .hole).holes+t.holes)) p q
    have h₁ : 1 ≤ (c.fill .hole).holes := by rw [c.holes_fill]; simp [Limb.holes]
    apply Copies.fill
    · apply iha (hl.trans_lt hp)
      intro he
      rw [he] at hb hp
      exact (Nat.not_le_of_lt hp) ((cubic_left (c := t.holes) hd).trans hb)
    · apply iht (hr.trans_lt hp)
      intro he
      rw [he] at hb hp
      exact (Nat.not_le_of_lt hp) ((Nat.le_add_right _ _).trans ((cubic_bill hd h₁).trans hb))

/-- A non-singleton with j+2 ports already pays for j−1 grant shifts. -/
private theorem Plan.many (h : Plan d t p) (hd : 2 ≤ d) (hf : t ≠ .fork .hole .hole)
    (i : ℕ) (hi : i+2 ≤ t.holes) : L d + d*(b d + d*i) ≤ p := by
  cases h with
  | tip | path => simp [Limb.holes] at hi
  | fork => exact (hf rfl).elim
  | @join c t p q ha ht =>
    have he := c.holes_fill t
    have he₁ := c.holes_fill .hole
    rw [Limb.holes] at he₁
    exact (port_bill (a := (c.fill .hole).holes) (c := t.holes) hd (by omega)
      (by omega)).trans (le_max_left ..)

/-- **Ranked-port extension.** For every parent bond, every connected plan
under the cap, and every fitting assignment to the other ports, the outgoing
message is at most K. No hypothesis is made about where the next cut occurs. -/
theorem Plan.extension (h : Plan d t p) (hd : 2 ≤ d) : Extends d t p := by
  induction h with
  | tip => intro w m r _ e _; cases e; exact Nat.zero_le _
  | path =>
    intro w m r _ e f
    cases e with
    | path e =>
      cases e
      exact (f.bound hd (mem_cons_self ..)).trans (grant_lt hd).le
  | fork =>
    intro w m r _ e f
    cases e with
    | @fork _ _ l n x y ex ey =>
      cases ex; cases ey
      exact reg_le ((f.bound hd (by simp)).trans (grant_lt hd).le)
        (lt_of_le_of_lt (f.bound hd (by simp)) (grant_lt hd))
  | @join c t p q ha ht iha iht =>
    intro w m r hp e h
    obtain ⟨u, v, x, rfl, ea, et⟩ := e.split c
    have h₁ : 1 ≤ (c.fill .hole).holes := by rw [c.holes_fill]; simp [Limb.holes]
    unfold merge peak at hp
    obtain ⟨hbill, horder⟩ := max_lt_iff.mp hp
    rcases min_lt_iff.mp horder with hleft | hright
    · obtain ⟨hpa, hpt⟩ := max_lt_iff.mp hleft
      refine parent_first hd iha iht hpa
        ((Nat.add_le_add_right (hold_bill hd h₁) _).trans_lt hpt) ?_ ea et h
      intro hw
      have hmul := Nat.mul_le_mul_left d (show w+1 ≤ d*(c.fill .hole).holes from hw)
      have := hold_bill hd h₁
      apply ht.cheap hd (by omega)
      intro he
      rw [he] at hbill
      exact (not_lt_of_ge ((Nat.add_le_add_left hmul _).trans (cubic_bill hd h₁))) hbill
    · obtain ⟨hpt, hpa⟩ := max_lt_iff.mp hright
      have hpow : d ≤ d^(t.holes+1) := by
        simpa using Nat.pow_le_pow_right (show 0 < d by omega) (show 1 ≤ t.holes+1 by omega)
      exact parent_second hd iha iht ((Nat.add_le_add_right hpow _).trans_lt hpa) hpt
        (fun hf hp => ha.cheap hd hp hf) (ha.many hd) ea et h

/-- A complete limb below L is a path. -/
theorem Plan.path_of_cheap (h : Plan d t p) (hd : 2 ≤ d) (ht : t.holes = 0)
    (hp : p < L d) : t.rank = 0 := by
  have hf : t ≠ .fork .hole .hole := by intro he; simp [he, Limb.holes] at ht
  simpa using h.cheap hd hp hf (Limb.eval ht)

end JoinOrder.SubcubicTTN

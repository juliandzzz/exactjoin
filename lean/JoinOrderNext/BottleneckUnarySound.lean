import JoinOrderNext.BottleneckUnaryTree
import JoinOrderNext.BottleneckCount

/-!
Extraction of the compressed trace from an arbitrary bushy plan on the
expanded unary spider. The only necessary tests are a forbidden cherry
and the strict half-unit threshold for hub charges.
-/

namespace JoinOrder.Bottleneck.Unary

open Finset

section Connectivity

variable {V : Type*} [Fintype V] [DecidableEq V] {d : TreeData V} {S : Finset V}
  {w : Finset V → ℤ} {B : ℤ}

/-- Erase costs to use the connected-support lemmas independently of the
chosen threshold test. The parent map and hence all crossings are unchanged. -/
private def erase (d : TreeData V) : TreeData V :=
  { d with q := fun _ => 0, base := fun _ => 0, atHub := rfl }

private theorem connected (h : Good d.problem w B S) : (erase d).Fits S := by
  obtain ⟨t, ⟨ht, hn, hc⟩, -⟩ := h
  refine ⟨t, ⟨ht, hn, ?_⟩, ?_⟩
  · clear ht hn
    induction t with
    | leaf => trivial
    | join l r il ir => exact ⟨hc.1, il hc.2.1, ir hc.2.2⟩
  · rw [within_iff_subtree]
    intro l r _
    simp [TreeData.weight, erase]

omit [Fintype V] in
private theorem pair_weight {x y : V} (hx : x ≠ d.hub) (hy : y ≠ d.hub)
    (he : d.parent y = x) : d.weight {x,y} = d.base x + d.q y := by
  have h := d.desc y hy
  rw [he] at h
  have hne : x ≠ y := fun e => h.ne (congrArg d.depth e)
  have hn : d.parent x ∉ ({x,y} : Finset V) := by
    intro hh
    have hlt := d.desc x hx
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with hh | hh <;> rw [hh] at hlt <;> omega
  rw [TreeData.weight, sum_insert (by simpa using hne), sum_singleton, ite_eq_right hn,
    ite_eq_left (show d.parent y ∈ ({x,y} : Finset V) by simp [he])]

end Connectivity

variable {m r R : ℕ} (I : X3C m r) (hR : 0 < R)

/-- On non-singletons, a positive test means a hub charge at least `R/2` or
a non-hub pair of positive weight not containing a first bank vertex. -/
def test (I : X3C m r) (hR : 0 < R) (S : Finset (Vertex I R)) : ℤ :=
  if none ∈ S then 2 * (tree I R).weight S - R + 1
  else if S.card = 2 ∧ ∀ a, launchV I hR a ∉ S then (tree I R).weight S else 0

abbrev HubClock (I : X3C m r) (hR : 0 < R) :=
  Clock (tree I R).problem (test I hR) 0 univ none

variable {I hR} {S : Finset (Vertex I R)}

/-- A private component is confined to a single arm. -/
private theorem one_arm (hs : Good (tree I R).problem (test I hR) 0 S) (hh : none ∉ S)
    {a b : Arm m} {i : Fin (word I R a).length} {j : Fin (word I R b).length}
    (hi : some ⟨a,i⟩ ∈ S) (hj : some ⟨b,j⟩ ∈ S) : a = b := by
  have least (c : Arm m) (k : Fin (word I R c).length) (hk : some ⟨c,k⟩ ∈ S) :
      ∃ l : Fin (word I R c).length, some ⟨c,l⟩ ∈ S ∧ parent I R (some ⟨c,l⟩) ∉ S := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      by_cases hp : parent I R (some ⟨c,k⟩) ∈ S
      · by_cases h0 : k.val = 0
        · simp only [parent, dite_eq_left h0] at hp
          exact (hh hp).elim
        · simp only [parent, dite_eq_right h0] at hp
          exact ih ⟨k.val - 1, by omega⟩ (by change k.val - 1 < k.val; omega) hp
      · exact ⟨k, hk, hp⟩
  obtain ⟨x, hx, hpx⟩ := least a i hi
  obtain ⟨y, hy, hpy⟩ := least b j hj
  have e := TreeData.top_unique (connected hs) hx hy (.inr hpx) (.inr hpy)
  exact (Sigma.mk.inj (Option.some.inj e)).1

private theorem edge_cost (a : Arm m) (i : Fin (word I R a).length) (hi : i.val ≠ 0)
    (hn : ∀ b, launchV I hR b ≠ parent I R (some ⟨a,i⟩)) :
    1 ≤ (tree I R).base (parent I R (some ⟨a,i⟩)) + (tree I R).q (some ⟨a,i⟩) := by
  have h : i.val - 1 + 1 = i.val := by omega
  simp only [parent, dite_eq_right hi] at hn ⊢
  change 1 ≤ alpha m r R a (i.val-1) + (word I R a)[i.val]
  have hlt : i.val - 1 + 1 < (word I R a).length := by omega
  have he := interval_pair _ (alpha m r R a) (i.val - 1) hlt
  simp only [h] at he
  rw [← he]
  rcases a with a | (_|_)
  · apply triple_forbidden I R a _ hlt
    intro heq
    apply hn a
    simp [launchV, heq]
  · exact run_forbidden _ _ _ hlt
  · exact run_forbidden _ _ _ hlt

private theorem cheap_edge {x y : Vertex I R} (hx : x ≠ none) (hy : y ≠ none)
    (he : parent I R y = x) (hc : test I hR {x,y} ≤ 0) :
    ∃ b, launchV I hR b ∈ ({x,y} : Finset (Vertex I R)) := by
  by_contra! hn
  have ne : x ≠ y := by
    have h := (tree I R).desc y hy
    change (tree I R).depth (parent I R y) < _ at h
    rw [he] at h
    exact fun e => h.ne (congrArg _ e)
  have hh : none ∉ ({x,y} : Finset (Vertex I R)) := by simp [Ne.symm hx, Ne.symm hy]
  rw [test, ite_eq_right hh, ite_eq_left ⟨by simp [ne], hn⟩, pair_weight hx hy he] at hc
  rcases y with _|⟨a,i⟩
  · exact hy rfl
  have hi : i.val ≠ 0 := by
    intro h; exact hx (he.symm.trans (by simp [parent,h]))
  have hs := edge_cost (I := I) (hR := hR) a i hi (by
    intro b hb
    exact hn b (mem_insert.mpr (.inl (hb.trans he))))
  rw [he] at hs
  omega

private theorem private_component (hs : Good (tree I R).problem (test I hR) 0 S) (hh : none ∉ S) :
    (∃ x, S = {x}) ∨ ∃ a, launchV I hR a ∈ S := by
  rcases hs.cherry with hx | ⟨x,hx,y,hy,he,hc⟩
  · exact .inl hx
  right
  have hx' : x ≠ none := by rintro rfl; contradiction
  have hy' : y ≠ none := by rintro rfl; contradiction
  rcases he with he | he
  · rw [pair_comm] at hc
    obtain ⟨a, ha⟩ := cheap_edge hy' hx' he.2 hc
    exact ⟨a, (insert_subset hy (singleton_subset_iff.mpr hx)) ha⟩
  · obtain ⟨a, ha⟩ := cheap_edge hx' hy' he.2 hc
    exact ⟨a, (insert_subset hx (singleton_subset_iff.mpr hy)) ha⟩

namespace HubClock

variable (c : HubClock I hR)

def support (v : Vertex I R) := univ.filter fun w => c.time w ≤ c.time v

theorem closed {v : Vertex I R} (hv : v ≠ none) :
    ∀ x ∈ support c v, parent I R x ∈ support c v := by
  have h := connected (c.arrives v (mem_univ _) hv).2.1
  have hh : none ∈ support c v := mem_filter.mpr ⟨mem_univ _, by rw [c.start]; omega⟩
  exact fun _ hx => TreeData.Fits.closed h hh hx

theorem cap {v : Vertex I R} (hv : v ≠ none) :
    2 * (tree I R).weight (support c v) < (R : ℤ) := by
  have h : test I hR (support c v) ≤ 0 := (c.arrives v (mem_univ _) hv).2.2
  have hh : none ∈ support c v := mem_filter.mpr ⟨mem_univ _, by rw [c.start]; omega⟩
  rw [test, ite_eq_left hh] at h
  omega

theorem reached {v : Vertex I R} (hv : v ≠ none) (a : Arm m) (i : Fin (word I R a).length) :
    c.time (some ⟨a,i⟩) ≤ c.time v ↔ i.val < cut (support c v) a := by
  rw [← mem_cut (closed c hv)]
  simp [support]

theorem monotone (a : Arm m) {i j : Fin (word I R a).length} (h : i.val ≤ j.val) :
    c.time (some ⟨a,i⟩) ≤ c.time (some ⟨a,j⟩) := by
  have hv : (some ⟨a,j⟩ : Vertex I R) ≠ none := by simp
  exact (reached c hv a i).mpr (h.trans_lt ((reached c hv a j).mp le_rfl))

def Single (v : Vertex I R) := ∀ w, c.time w = c.time v → w = v

private theorem single_of_no_launch (a : Arm m) (i : Fin (word I R a).length)
    (hn : ∀ b, a = .inl b → c.time (launchV I hR b) ≠ c.time (some ⟨a,i⟩)) :
    Single c (some ⟨a,i⟩) := by
  let v : Vertex I R := some ⟨a,i⟩
  let S := univ.filter (fun x => c.time x = c.time v)
  have hv : v ≠ none := by simp [v]
  have hm : v ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hs : Good (tree I R).problem (test I hR) 0 S := (c.arrives v (mem_univ _) hv).1
  have hh : none ∉ S := by
    intro h
    have hpos := c.pos v (mem_univ _) hv
    exact hpos.ne (c.start.symm.trans (mem_filter.mp h).2)
  rcases private_component hs hh with ⟨x, hx⟩ | ⟨b,hb⟩
  · intro w hw
    have : w ∈ S := mem_filter.mpr ⟨mem_univ _, hw⟩
    rw [hx, mem_singleton] at this hm
    exact this.trans hm.symm
  · exact (hn b (one_arm hs hh hm hb) (mem_filter.mp hb).2).elim

theorem gate_single : Single c (gateV I hR) := by
  apply single_of_no_launch
  intro b h; cases h

theorem payment_single (e : Fin m × Fin 6)
    (he : c.time (launchV I hR e.1) < c.time (paymentV I hR e)) :
    Single c (paymentV I hR e) := by
  apply single_of_no_launch
  intro b h
  cases h
  exact he.ne

theorem cut_single (a : Arm m) (i : Fin (word I R a).length) (h : Single c (some ⟨a,i⟩)) :
    cut (support c (some ⟨a,i⟩)) a = i.val+1 := by
  have hv : (some ⟨a,i⟩ : Vertex I R) ≠ none := by simp
  have hlo := (reached c hv a i).mp le_rfl
  let S := support c (some ⟨a,i⟩)
  have hsub : univ.filter (fun j => some ⟨a,j⟩ ∈ S) ⊆ Iic i := by
    intro j hj
    apply mem_Iic.mpr
    by_contra! hji
    have ht := (mem_filter.mp (mem_filter.mp hj).2).2
    have he := h _ (le_antisymm ht (monotone c a hji.le))
    have : j = i := eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2
    exact hji.ne this.symm
  have hhi : cut S a ≤ i.val+1 := (card_le_card hsub).trans (Fin.card_Iic _).le
  exact le_antisymm hhi hlo

theorem gate_cut : cut (support c (gateV I hR)) (.inr false) = r*R := by
  have h := cut_single c _ _ (gate_single c)
  have hp := Nat.mul_pos I.hr hR
  exact h.trans (Nat.sub_add_cancel hp)

theorem payment_cut (e : Fin m × Fin 6)
    (he : c.time (launchV I hR e.1) < c.time (paymentV I hR e)) :
    cut (support c (paymentV I hR e)) (.inl e.1) = peak I R e := by
  have h := cut_single c _ _ (payment_single c e he)
  have hp := peak_after_bank I hR e
  exact h.trans (Nat.sub_add_cancel (by omega))

theorem prior (e : Fin m × Fin 6) :
    c.time (launchV I hR e.1) ≤ c.time (paymentV I hR e) := by
  apply monotone
  change H m r R ≤ peak I R e - 1
  have hp := peak_after_bank I hR e
  rw [bank, length_run] at hp
  omega

theorem unique (e f : Fin m × Fin 6)
    (he : c.time (launchV I hR e.1) < c.time (paymentV I hR e))
    (h : c.time (paymentV I hR e) = c.time (paymentV I hR f)) : e = f := by
  have heq := (payment_single c e he _ h.symm).symm
  obtain ⟨a,i⟩ := e
  obtain ⟨b,j⟩ := f
  have hab : a = b := Sum.inl.inj (Sigma.mk.inj (Option.some.inj heq)).1
  subst b
  have hj : peak I R (a,i) - 1 = peak I R (a,j) - 1 :=
    congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Option.some.inj heq)).2)
  have hi := peak_after_bank I hR (a,i)
  have hj' := peak_after_bank I hR (a,j)
  exact Prod.ext rfl ((peak_strictMono I hR a).injective (by dsimp; omega))


def L (a : Fin m) := c.time (launchV I hR a)
def P (e : Fin m × Fin 6) := c.time (paymentV I hR e)
def G := c.time (gateV I hR)

def lower (S : Finset (Vertex I R)) (a : Fin m) : ℤ :=
  earned I R a (cut S (.inl a)) - (if H m r R < cut S (.inl a) then (R : ℤ) else 0)

theorem lower_sum {v : Vertex I R} (hv : v ≠ none) :
    (∑ a, lower (support c v) a) =
      ↑((univ.filter fun e => P c e ≤ c.time v).card*R) -
      ↑((univ.filter fun a => L c a ≤ c.time v).card*R) := by
  have hl (a : Fin m) : H m r R < cut (support c v) (.inl a) ↔ L c a ≤ c.time v :=
    by symm; exact reached c hv _ _
  have hp (e : Fin m × Fin 6) :
      peak I R e ≤ cut (support c v) (.inl e.1) ↔ P c e ≤ c.time v := by
    have h : P c e ≤ c.time v ↔ peak I R e - 1 < cut (support c v) (.inl e.1) :=
      reached c hv _ _
    rw [h]
    have := peak_after_bank I hR e
    omega
  simp only [lower, earned, sum_sub_distrib]
  congr 1
  · rw [Nat.cast_mul, ← nsmul_eq_mul, ← sum_const, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
    simp only [hp (a,j)]
  · rw [Nat.cast_mul, ← nsmul_eq_mul, ← sum_const, sum_filter]
    simp only [hl]

theorem summed {v : Vertex I R} (hv : v ≠ none) (bonus : ℕ)
    (hb : bonus = 0 ∨ ∃ a, lower (support c v) a + ↑(bonus*R) ≤
      charge (triple I R a) (cut (support c v) (.inl a))) :
    ↑((univ.filter fun e => P c e ≤ c.time v).card*R) -
      (↑((univ.filter fun a => L c a ≤ c.time v).card*R) : ℤ) + ↑(bonus*R) +
      charge (gate m r R) (cut (support c v) (.inr false)) - ↑(R/4) ≤
      (tree I R).weight (support c v) := by
  let S := support c v
  let slack (a : Fin m) := charge (triple I R a) (cut S (.inl a)) - lower S a
  have hs : ∀ a ∈ univ, 0 ≤ slack a := fun a _ => sub_nonneg.mpr (triple_min I hR a _)
  have h : (↑(bonus*R) : ℤ) ≤ ∑ a, slack a := by
    rcases hb with rfl | ⟨a, ha⟩
    · simpa only [zero_mul, Nat.cast_zero] using sum_nonneg hs
    · refine le_trans ?_ (single_le_sum hs (mem_univ a))
      unfold slack S; omega
  dsimp only [slack, S] at h
  rw [sum_sub_distrib, lower_sum c hv] at h
  rw [weight_eq (closed c hv), buffer_charge]
  omega

private theorem round {p n : ℕ} (hR : 0 < R)
    (h : 2 * ((↑(p*R) : ℤ) - ↑(n*R) - ↑(R/4)) < R) : p ≤ n := by
  by_contra! hlt
  have he := Nat.mul_le_mul_right R (show n+1 ≤ p from hlt)
  rw [Nat.add_mul, one_mul] at he
  omega

theorem gate_bound :
    r + (univ.filter fun e => P c e ≤ G c).card ≤ (univ.filter fun a => L c a ≤ G c).card := by
  have hv : gateV I hR ≠ none := by simp [gateV]
  have h := summed c hv 0 (.inl rfl)
  have hh := cap c hv
  rw [gate_cut, gate_peak, ← Nat.cast_mul, zero_mul, Nat.cast_zero] at h
  apply round hR
  rw [Nat.add_mul]
  unfold G
  omega

theorem peak_bound (e : Fin m × Fin 6) (he : L c e.1 < P c e) :
    D m r + I.label e + (univ.filter fun f => P c f ≤ P c e).card ≤
      (univ.filter fun a => L c a ≤ P c e).card + 5*m := by
  have hv : paymentV I hR e ≠ none := by simp [paymentV]
  have hc : lower (support c (paymentV I hR e)) e.1 + ↑((D m r + I.label e)*R) ≤
      charge (triple I R e.1) (cut (support c (paymentV I hR e)) (.inl e.1)) := by
    have h := peak_after_bank I hR e
    rw [bank, length_run] at h
    rw [lower, payment_cut c e he, ite_eq_left (show H m r R < peak I R e by omega)]
    exact triple_peak I hR e
  have hb := summed c hv (D m r + I.label e) (.inr ⟨_, hc⟩)
  have hh := cap c hv
  have hg := gate_min m r R (cut (support c (paymentV I hR e)) (.inr false))
  apply round hR
  rw [Nat.add_mul, Nat.add_mul _ (5*m)]
  change 2 * ((↑((D m r + I.label e)*R +
      (univ.filter fun f => P c f ≤ c.time (paymentV I hR e)).card*R) : ℤ) -
    ↑((univ.filter fun a => L c a ≤ c.time (paymentV I hR e)).card*R + 5*m*R) - ↑(R/4)) < R
  omega

def trace : I.Trace where
  L := L c
  P := P c
  G := G c
  prior := prior c
  unique e f he _ := unique c e f he
  gate := gate_bound c
  peak := peak_bound c

end HubClock

/-- Neither the shape of the bushy plan nor a normal form for private
blocks is assumed. The two local tests suffice at any positive repetition. -/
theorem sound_test (I : X3C m r) (hR : 0 < R)
    (h : Good (tree I R).problem (test I hR) 0 univ) : Nonempty I.Trace := by
  obtain ⟨c⟩ := h.clock (mem_univ none)
  exact ⟨HubClock.trace c⟩

theorem sound (I : X3C m r) (hR : 0 < R) (h : (tree I R).Fits univ) : Nonempty I.Trace := by
  apply sound_test I hR
  obtain ⟨t, ht, hw⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [within_iff_subtree] at hw ⊢
  intro l r hs
  have hle := hw l r hs
  unfold test
  split_ifs <;> omega

/-- On a NO instance every valid plan contains a real internal support where
one of the two robust obstructions is visible, prior to any perturbation. -/
theorem no_cover_violation (I : X3C m r) (hR : 0 < R) (hno : ¬∃ A, I.Cover A)
    {t : JoinTree (Vertex I R)} (ht : IsValidPlan (tree I R).problem t) :
    ∃ l r, Subtree (.join l r) t ∧
      let S := (JoinTree.join l r).leafSet
      (none ∈ S ∧ (R : ℤ) ≤ 2 * (tree I R).weight S) ∨
      (none ∉ S ∧ S.card = 2 ∧ (∀ a, launchV I hR a ∉ S) ∧ 1 ≤ (tree I R).weight S) := by
  have hn : ¬Within (test I hR) 0 t := by
    intro hw
    obtain ⟨tr⟩ := sound_test I hR ⟨t, ⟨ht.1.2, ht.1.1, ht.2⟩, hw⟩
    exact hno tr.decode
  obtain ⟨l,r,hs,hb⟩ := not_within_gap hn
  refine ⟨l,r,hs,?_⟩
  dsimp only
  unfold test at hb
  split at hb
  · exact .inl ⟨by assumption, by omega⟩
  · split at hb
    · next h => exact .inr ⟨by assumption, h.1, h.2, by omega⟩
    · omega

end JoinOrder.Bottleneck.Unary

import JoinOrder.Hardness

/-!
# Binary-encoded hardness on trees and on subcubic trees

The reduction is factored through `Hardness.MCSumInstance`. The main results
`theorem_3_1_complete` and `corollary_3_1_complete` combine the carry-free
encoding, bounds on the reduced fractions, and the decision and optimization
equivalences. `ExactBudget` includes the actual seed inventory at both caps.

The path gadget uses a larger (still polynomial-bit) base on its neutral ports
so any port support not containing the hub already exceeds the cap. Deleting
the ports is then cost-nonincreasing. Inserting them into the completeness
witness costs exactly `k L H`; the original quadratic-well slack covers it.
-/

open JoinOrder.Hardness JoinOrder.QueryGraph SimpleGraph

namespace JoinOrder.HardnessComplete

noncomputable section

/-! ## Multicolored Clique to raw multiple-choice sum -/

/-- The vertex labelled `p` in a color class has one-based number `p.val + 1`. -/
structure MulticoloredCliqueInstance where
  c : Nat
  m : Nat
  hc : 1 ≤ c
  hm : 1 ≤ m
  Adj : Fin c → Fin m → Fin c → Fin m → Prop
  symm : ∀ {i p j q}, Adj i p j q → Adj j q i p

def MulticoloredCliqueInstance.HasClique (mc : MulticoloredCliqueInstance) : Prop :=
  ∃ p : Fin mc.c → Fin mc.m, ∀ i j, i ≠ j → mc.Adj i (p i) j (p j)

def listCount (mc : MulticoloredCliqueInstance) : Nat :=
  mc.c + mc.c * (mc.c - 1) / 2

theorem listCount_pos (mc : MulticoloredCliqueInstance) : 1 ≤ listCount mc :=
  mc.hc.trans (Nat.le_add_right _ _)

theorem listCount_le (mc : MulticoloredCliqueInstance) : listCount mc ≤ mc.c ^ 2 := by
  have := Nat.mul_le_mul_left mc.c mc.hc
  rw [Nat.mul_one] at this
  rw [listCount, Nat.mul_sub_one, sq]
  omega

/-- Least significant digit first. Fixed length retains leading zero digits. -/
private def radixValue (b : Nat) : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, d => d 0 + b * radixValue b (n := n) (fun i => d i.succ)

private theorem radixValue_lt {b n : Nat} (d : Fin n → Nat) (hd : ∀ i, d i < b) :
    radixValue b d < b ^ n := by
  induction n with
  | zero => simp [radixValue]
  | succ n ih =>
    have ht := ih (fun i => d i.succ) (fun i => hd i.succ)
    rw [radixValue, pow_succ']
    exact (Nat.add_lt_add_right (hd 0) _).trans_le (by
      rw [Nat.add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ht)

private theorem radixValue_inj {b n : Nat} (d e : Fin n → Nat)
    (hd : ∀ i, d i < b) (he : ∀ i, e i < b) (h : radixValue b d = radixValue b e) :
    ∀ i, d i = e i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [radixValue, radixValue] at h
    have h0 := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
      Nat.mod_eq_of_lt (he 0)] at h0
    have hb : b ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt (hd 0))
    rw [h0, Nat.add_left_cancel_iff, Nat.mul_right_inj hb] at h
    exact Fin.cases h0 (ih (fun i => d i.succ) (fun i => e i.succ)
      (fun i => hd i.succ) (fun i => he i.succ) h)

private theorem sum_radixValue {ι : Type} [Fintype ι] {n : Nat} (b : Nat) (d : ι → Fin n → Nat) :
    (∑ i, radixValue b (d i)) = radixValue b (fun j => ∑ i, d i j) := by
  induction n with
  | zero => simp [radixValue]
  | succ n ih =>
    simp only [radixValue, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih (fun i j => d i j.succ)]

section CliqueEncoding

variable (mc : MulticoloredCliqueInstance)

/-- An unordered pair is represented by its larger color and a smaller color. -/
private abbrev ColorPair := Σ i : Fin mc.c, Fin i.val

private theorem twice_card_pairs : Fintype.card (ColorPair mc) * 2 = mc.c * (mc.c - 1) := by
  have tri (n : Nat) : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_sub_one, Nat.succ_sub_one, Nat.succ_mul]
      have hn := Nat.le_mul_self n
      omega
  simp only [ColorPair, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  exact tri _

private def rowIndex : (Fin mc.c ⊕ ColorPair mc) ≃ Fin (listCount mc) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, listCount, ← twice_card_pairs mc]
    omega)

private abbrev Position := ColorPair mc × Bool

private theorem card_positions_le : Fintype.card (Position mc) ≤ mc.c ^ 2 := by
  unfold Position
  rw [Fintype.card_prod, Fintype.card_bool, twice_card_pairs, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private def lower (a : ColorPair mc) : Fin mc.c :=
  ⟨a.2.val, a.2.isLt.trans a.1.isLt⟩

/-- The Boolean selects the first or second orientation of the pair. -/
private def sourceColor (s : Position mc) : Fin mc.c :=
  if s.2 then s.1.1 else lower mc s.1

private abbrev Endpoints := Fin mc.m × Fin mc.m

private def edgeAt (a : ColorPair mc) (q : Endpoints mc) : Prop :=
  mc.Adj a.1 q.1 (lower mc a) q.2

private def vertexDigit (i : Fin mc.c) (p : Fin mc.m) (s : Position mc) : Nat :=
  if sourceColor mc s = i then p.val + 1 else 0

private def edgeDigit (a : ColorPair mc) (q : Endpoints mc) (s : Position mc) : Nat :=
  if s.1 = a then mc.m - ((if s.2 then q.1 else q.2).val + 1) else 0

private def encodeDigits (d : Position mc → Nat) : Nat :=
  radixValue (2 * mc.m + 1) (fun j => d ((Fintype.equivFin (Position mc)).symm j))

private def vertexList (i : Fin mc.c) : Finset Nat :=
  Finset.univ.image (fun p => encodeDigits mc (vertexDigit mc i p))

private def pairList (a : ColorPair mc) : Finset Nat := by
  classical
  exact (Finset.univ.filter (edgeAt mc a)).image (fun q => encodeDigits mc (edgeDigit mc a q))

/-- One list per color and per unordered color pair, including empty edge lists. -/
def rawLists (i : Fin (listCount mc)) : Finset Nat :=
  Sum.elim (vertexList mc) (pairList mc) ((rowIndex mc).symm i)

def rawTarget : Nat := encodeDigits mc (fun _ => mc.m)

theorem rawSize (i : Fin (listCount mc)) : (rawLists mc i).card ≤ mc.m ^ 2 := by
  classical
  unfold rawLists
  cases (rowIndex mc).symm i with
  | inl v =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, sq]
    exact Nat.le_mul_self _
  | inr a =>
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp [Endpoints, sq]

private theorem encodeDigits_lt (d : Position mc → Nat) (hd : ∀ s, d s < 2 * mc.m + 1) :
    encodeDigits mc d < 2 ^ (mc.c ^ 2 * (Nat.log2 mc.m + 3)) := by
  have hb : 2 * mc.m + 1 ≤ 2 ^ (Nat.log2 mc.m + 3) := by
    have h : mc.m < 2 ^ (Nat.log2 mc.m + 1) := Nat.lt_log2_self
    rw [show mc.m.log2 + 3 = mc.m.log2 + 1 + 2 from rfl, pow_add, pow_two]
    omega
  unfold encodeDigits
  refine (radixValue_lt _ (fun j => hd _)).trans_le ?_
  rw [Nat.mul_comm (mc.c ^ 2), Nat.pow_mul]
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (card_positions_le mc))

theorem rawBits : rawTarget mc < 2 ^ (mc.c ^ 2 * (Nat.log2 mc.m + 3)) ∧
    ∀ i, ∀ x ∈ rawLists mc i, x < 2 ^ (mc.c ^ 2 * (Nat.log2 mc.m + 3)) := by
  refine ⟨encodeDigits_lt mc (fun _ => mc.m) (fun _ => by omega), ?_⟩
  intro i x hx
  unfold rawLists at hx
  cases h : (rowIndex mc).symm i with
  | inl v =>
    rw [h] at hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    apply encodeDigits_lt
    intro s
    unfold vertexDigit
    split <;> omega
  | inr a =>
    rw [h] at hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    apply encodeDigits_lt
    intro s
    unfold edgeDigit
    split <;> omega

private def pickedDigits (p : Fin mc.c → Fin mc.m) (q : ColorPair mc → Endpoints mc) :
    (Fin mc.c ⊕ ColorPair mc) → Position mc → Nat :=
  Sum.elim (fun i => vertexDigit mc i (p i)) (fun a => edgeDigit mc a (q a))

/-- Only one vertex and one edge contribute at the oriented pair `s`. -/
private theorem sum_pickedDigits (p : Fin mc.c → Fin mc.m) (q : ColorPair mc → Endpoints mc)
    (s : Position mc) :
    (∑ i, pickedDigits mc p q i s) = (p (sourceColor mc s)).val + 1 +
      (mc.m - ((if s.2 then (q s.1).1 else (q s.1).2).val + 1)) := by
  rw [Fintype.sum_sum_type]
  simp [pickedDigits, vertexDigit, edgeDigit]

/-- Carry-free addition forces both endpoints of every chosen edge to be the
chosen vertices of its colors. -/
private theorem sum_encoded_iff (p : Fin mc.c → Fin mc.m) (q : ColorPair mc → Endpoints mc) :
    (∑ i, encodeDigits mc (pickedDigits mc p q i)) = rawTarget mc ↔
    ∀ a, q a = (p a.1, p (lower mc a)) := by
  have hsum : (∑ i, encodeDigits mc (pickedDigits mc p q i)) =
      encodeDigits mc (fun s => ∑ i, pickedDigits mc p q i s) := by
    unfold encodeDigits
    rw [sum_radixValue]
  rw [hsum]
  constructor
  · intro h a
    have hd (s : Position mc) : (∑ i, pickedDigits mc p q i s) < 2 * mc.m + 1 := by
      rw [sum_pickedDigits]
      have := (p (sourceColor mc s)).isLt
      omega
    have he (s : Position mc) : (∑ i, pickedDigits mc p q i s) = mc.m := by
      let e := Fintype.equivFin (Position mc)
      have hx := radixValue_inj (b := 2 * mc.m + 1)
        (fun j => ∑ i, pickedDigits mc p q i (e.symm j)) (fun _ => mc.m)
        (fun j => hd _) (fun _ => by omega) h (e s)
      simpa only [Equiv.symm_apply_apply] using hx
    have hh := he (a, true)
    have hl := he (a, false)
    rw [sum_pickedDigits] at hh hl
    simp [sourceColor] at hh hl
    have endpoint (u v : Fin mc.m) (h : u.val + 1 + (mc.m - (v.val + 1)) = mc.m) : v = u := by
      apply Fin.ext
      omega
    exact Prod.ext (endpoint _ _ hh) (endpoint _ _ hl)
  · intro h
    unfold rawTarget
    apply congrArg (encodeDigits mc)
    funext s
    rw [sum_pickedDigits, h]
    rcases s with ⟨a, b⟩
    cases b <;> simp [sourceColor]

theorem clique_raw_iff : mc.HasClique ↔ ∃ x : Fin (listCount mc) → Nat,
    (∀ i, x i ∈ rawLists mc i) ∧ (∑ i, x i) = rawTarget mc := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    let q (a : ColorPair mc) : Endpoints mc := (p a.1, p (lower mc a))
    let f i := encodeDigits mc (pickedDigits mc p q i)
    refine ⟨fun i => f ((rowIndex mc).symm i), ?_, ?_⟩
    · intro i
      simp only [rawLists]
      cases (rowIndex mc).symm i with
      | inl v => exact Finset.mem_image.mpr ⟨p v, Finset.mem_univ _, rfl⟩
      | inr a =>
        have hne : a.1 ≠ lower mc a := (show lower mc a < a.1 from a.2.isLt).ne'
        exact Finset.mem_image.mpr ⟨q a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp _ _ hne⟩, rfl⟩
    · exact ((rowIndex mc).symm.sum_comp f).trans ((sum_encoded_iff mc p q).mpr (fun _ => rfl))
  · rintro ⟨x, hx, ht⟩
    have hv (i : Fin mc.c) : ∃ p, encodeDigits mc (vertexDigit mc i p) =
        x (rowIndex mc (.inl i)) := by
      have h := hx (rowIndex mc (.inl i))
      rw [rawLists, Equiv.symm_apply_apply] at h
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      exact ⟨p, hp⟩
    have he (a : ColorPair mc) : ∃ q, edgeAt mc a q ∧ encodeDigits mc (edgeDigit mc a q) =
        x (rowIndex mc (.inr a)) := by
      have h := hx (rowIndex mc (.inr a))
      rw [rawLists, Equiv.symm_apply_apply] at h
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h
      exact ⟨q, (Finset.mem_filter.mp hq).2, heq⟩
    choose p hp using hv
    choose q hq hval using he
    have hsum : (∑ i, encodeDigits mc (pickedDigits mc p q i)) = rawTarget mc := by
      refine (Fintype.sum_equiv (rowIndex mc) _ x ?_).trans ht
      rintro (i | a)
      · exact hp i
      · exact hval a
    have heq := (sum_encoded_iff mc p q).mp hsum
    have edge (i j : Fin mc.c) (hji : j < i) : mc.Adj i (p i) j (p j) := by
      let a : ColorPair mc := ⟨i, ⟨j.val, hji⟩⟩
      have ha := hq a
      rw [heq a] at ha
      exact ha
    refine ⟨p, fun i j hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact mc.symm (edge j i h)
    · exact edge i j h

end CliqueEncoding

open JoinTree

section MCNormalization

/-! ### Normalizing finite multiple-choice lists -/

private def mcDiffs (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: xs => (b - a) :: mcDiffs b xs

private def mcSort (S : Finset Nat) := S.toList.mergeSort

private def mcBase (S : Finset Nat) := (mcSort S).headD 0

private def mcGaps (S : Finset Nat) := mcDiffs (mcBase S) (mcSort S).tail

/-- Prefixes of consecutive differences recover precisely the sorted entries. -/
private theorem mcGaps_spec (S : Finset Nat) (hs : S.Nonempty) :
    (mcGaps S).length + 1 = S.card ∧ (∀ d ∈ mcGaps S, 1 ≤ d) ∧
    ∀ x, x ∈ S ↔ ∃ p ≤ (mcGaps S).length, x = mcBase S + ((mcGaps S).take p).sum := by
  obtain ⟨z, hz⟩ := hs
  have hmem : ∀ x, x ∈ S ↔ x ∈ mcSort S := by simp [mcSort]
  have hlen : S.card = (mcSort S).length := by simp [mcSort]
  have hsort : (mcSort S).Pairwise (· < ·) := by
    have hnd : (mcSort S).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr S.nodup_toList
    have hle : (mcSort S).Pairwise (fun a b => decide (a ≤ b) = true) :=
      List.pairwise_mergeSort (by simp; omega) (by simp; omega) _
    exact hle.imp₂ (fun _ _ h hn => lt_of_le_of_ne (of_decide_eq_true h) hn)
      (List.nodup_iff_pairwise_ne.mp hnd)
  have hz' := (hmem z).mp hz
  unfold mcGaps mcBase
  simp only [hlen, hmem]
  clear hlen hmem
  generalize mcSort S = l at hz' hsort ⊢
  cases l with
  | nil => contradiction
  | cons a xs =>
    clear hz'
    simp only [List.tail_cons, List.headD_cons, List.length_cons]
    induction xs generalizing a with
    | nil => simp [mcDiffs]
    | cons b ys ih =>
      obtain ⟨h, hs⟩ := List.pairwise_cons.mp hsort
      have hab : a < b := h b (by simp)
      obtain ⟨hlen, hpos, hmem⟩ := ih b hs
      refine ⟨by simp [mcDiffs, hlen], ?_, ?_⟩
      · intro d hd
        rw [mcDiffs, List.mem_cons] at hd
        rcases hd with rfl | hd
        · omega
        exact hpos d hd
      · intro x
        rw [List.mem_cons, hmem x, mcDiffs]
        constructor
        · rintro (rfl | ⟨p, hp, rfl⟩)
          · exact ⟨0, Nat.zero_le _, by simp⟩
          · refine ⟨p + 1, Nat.succ_le_succ hp, ?_⟩
            rw [List.take_succ_cons, List.sum_cons]
            omega
        · rintro ⟨_ | p, hp, hx⟩
          · exact .inl (by simpa using hx)
          · right
            refine ⟨p, Nat.le_of_succ_le_succ hp, ?_⟩
            rw [List.take_succ_cons, List.sum_cons] at hx
            omega

variable {k : Nat}

/-- Keep all selectors, using a single nonconstant list `{0, d}` and target `1`. -/
private def mcFixed (hk : 1 ≤ k) (d : Nat) (hd : 1 ≤ d) : MCSumInstance :=
  let gs : Fin k → List Nat := fun i => if i = ⟨0, hk⟩ then [d] else []
  have h : 1 ≤ ∑ i, (gs i).sum := by
    simpa [gs, apply_ite List.sum] using hd
  ⟨k, hk, gs, by intro i; dsimp [gs]; split <;> simp [hd], 1, h, h⟩

private theorem mcFixed_iff (hk : 1 ≤ k) (d : Nat) (hd : 1 ≤ d) :
    (mcFixed hk d hd).HasSolution ↔ d = 1 := by
  let i₀ : Fin k := ⟨0, hk⟩
  let gs (i : Fin k) := if i = i₀ then [d] else []
  have hsum (p : Fin k → Nat) : (∑ i, ((gs i).take (p i)).sum) = ([d].take (p i₀)).sum := by
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · simp [gs]
    · intro i _ hi
      simp [gs, hi]
  change (∃ p : Fin k → Nat, (∀ i, p i ≤ (gs i).length) ∧
    (∑ i, ((gs i).take (p i)).sum) = 1) ↔ _
  simp only [hsum]
  constructor
  · rintro ⟨p, -, hp⟩
    cases h : p i₀ <;> simp [h] at hp
    exact hp
  · intro hd₁
    refine ⟨fun i => (gs i).length, fun _ => le_rfl, ?_⟩
    simp [gs, hd₁]

variable (hk : 1 ≤ k) (L : Fin k → Finset Nat) (T : Nat)

private theorem mcRows_iff :
    (∃ x : Fin k → Nat, (∀ i, x i ∈ L i) ∧ (∑ i, x i) = T) ↔
    (∀ i, (L i).Nonempty) ∧ ∃ p : Fin k → Nat, (∀ i, p i ≤ (mcGaps (L i)).length) ∧
      (∑ i, mcBase (L i)) + (∑ i, ((mcGaps (L i)).take (p i)).sum) = T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hn : ∀ i, (L i).Nonempty := fun i => ⟨x i, hx i⟩
    choose p hp he using fun i => ((mcGaps_spec _ (hn i)).2.2 _).mp (hx i)
    refine ⟨hn, p, hp, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  · rintro ⟨hn, p, hp, he⟩
    refine ⟨fun i => mcBase (L i) + ((mcGaps (L i)).take (p i)).sum, ?_, ?_⟩
    · exact fun i => ((mcGaps_spec _ (hn i)).2.2 _).mpr ⟨p i, hp i, rfl⟩
    · rwa [Finset.sum_add_distrib]

/-- Subtract all minima and encode the remaining choices by consecutive gaps.
Empty lists and out-of-range targets give a fixed NO; the minimum sum gives a fixed YES. -/
def normalizeMC : MCSumInstance :=
  let B := ∑ i, mcBase (L i)
  if h : (∀ i, (L i).Nonempty) ∧ B ≤ T ∧ T - B ≤ ∑ i, (mcGaps (L i)).sum then
    if ht : T = B then mcFixed hk 1 le_rfl
    else
      have hp : 1 ≤ T - B := by omega
      ⟨k, hk, fun i => mcGaps (L i), fun i => (mcGaps_spec _ (h.1 i)).2.1,
        T - B, hp.trans h.2.2, h.2.2⟩
  else mcFixed hk 2 (by decide)

theorem normalizeMC_k : (normalizeMC hk L T).k = k := by
  simp only [normalizeMC]
  split_ifs <;> rfl

theorem normalizeMC_pos : 1 ≤ (normalizeMC hk L T).target := by
  simp only [normalizeMC]
  split_ifs <;> simp only [mcFixed] <;> omega

theorem normalizeMC_iff :
    (∃ x : Fin k → Nat, (∀ i, x i ∈ L i) ∧ (∑ i, x i) = T) ↔
      (normalizeMC hk L T).HasSolution := by
  rw [mcRows_iff]
  simp only [normalizeMC]
  split
  next h =>
    rw [and_iff_right h.1]
    split
    next ht =>
      rw [mcFixed_iff]
      exact iff_of_true ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [ht]⟩ rfl
    next ht =>
      simp only [MCSumInstance.HasSolution, MCSumInstance.choiceVal]
      refine exists_congr fun p => and_congr_right fun _ => ?_
      omega
  next h =>
    rw [mcFixed_iff]
    refine iff_of_false ?_ (by decide)
    rintro ⟨hn, p, _, he⟩
    have hw : (∑ i, ((mcGaps (L i)).take (p i)).sum) ≤ ∑ i, (mcGaps (L i)).sum :=
      Finset.sum_le_sum fun i _ =>
        (List.take_sublist (p i) _).sum_le_sum fun _ _ => Nat.zero_le _
    exact h ⟨hn, by omega, by omega⟩

theorem normalizeMC_bounds {m b : Nat} (hm : 1 ≤ m) (hb : 2 ≤ b)
    (hs : ∀ i, (L i).card ≤ m) (hT : T < 2 ^ b) (hL : ∀ i, ∀ x ∈ L i, x < 2 ^ b) :
    (normalizeMC hk L T).target < 2 ^ b ∧ ∀ i,
      ((normalizeMC hk L T).gaps i).length ≤ m ∧ ((normalizeMC hk L T).gaps i).sum < 2 ^ b := by
  have hsmall : 2 < 2 ^ b :=
    lt_of_lt_of_le (by decide : 2 < (2 : Nat) ^ 2) (Nat.pow_le_pow_right (by decide) hb)
  let P (I : MCSumInstance) := I.target < 2 ^ b ∧
    ∀ i, (I.gaps i).length ≤ m ∧ (I.gaps i).sum < 2 ^ b
  change P (normalizeMC hk L T)
  simp only [normalizeMC]
  split_ifs with h ht <;> simp only [P, mcFixed] <;> refine ⟨by omega, fun i => ?_⟩
  · split <;> simp
    omega
  · obtain ⟨hlen, _, hmem⟩ := mcGaps_spec _ (h.1 i)
    have hmax := hL i (mcBase (L i) + (mcGaps (L i)).sum)
      ((hmem _).mpr ⟨_, le_rfl, by rw [List.take_length]⟩)
    have := hs i
    omega
  · split <;> simp
    omega

end MCNormalization

/-! ## Binary size of the scaled rational gadget -/

/-- Unsigned binary length, counting one bit for zero. -/
def bitLen (n : Nat) : Nat := Nat.log2 n + 1

/-- Componentwise bit bound for a reduced rational. -/
def RatBits (q : Rat) (b : Nat) : Prop :=
  bitLen q.num.natAbs ≤ b ∧ bitLen q.den ≤ b

private theorem bitLen_of_lt {m b : Nat} (hb : 1 ≤ b) (h : m < 2 ^ b) : bitLen m ≤ b := by
  by_cases hm : m = 0
  · subst m; exact hb
  · exact (Nat.log2_lt hm).mpr h

private theorem bitLen_mono {m n : Nat} (h : m ≤ n) : bitLen m ≤ bitLen n :=
  bitLen_of_lt (Nat.succ_pos _) (h.trans_lt Nat.lt_log2_self)

private theorem bitLen_mul {m n a b : Nat} (hm : bitLen m ≤ a) (hn : bitLen n ≤ b) :
    bitLen (m * n) ≤ a + b := by
  apply bitLen_of_lt (by unfold bitLen at hm; omega)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hm))
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hn))

private theorem bitLen_add {m n b : Nat} (hm : bitLen m ≤ b) (hn : bitLen n ≤ b) :
    bitLen (m + n) ≤ b + 1 := by
  apply bitLen_of_lt (Nat.succ_pos _)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_lt_add
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hm))
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hn))

namespace RatBits

variable {q r : Rat} {a b : Nat}

private theorem mono (hq : RatBits q a) (h : a ≤ b) : RatBits q b :=
  ⟨hq.1.trans h, hq.2.trans h⟩

private theorem natCast {n : Nat} (h : bitLen n ≤ a) : RatBits (n : Rat) a := by
  rw [RatBits, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact ⟨h, (show bitLen 1 ≤ bitLen n from Nat.succ_pos _).trans h⟩

private theorem ceil (hq : RatBits q a) : bitLen (Nat.ceil q) ≤ a := by
  apply le_trans (bitLen_mono _) hq.1
  apply Nat.ceil_le.mpr
  calc
    q = (q.num : Rat) / q.den := q.num_div_den.symm
    _ ≤ (q.num.natAbs : Rat) := by
      rw [div_le_iff₀ (by exact_mod_cast q.den_pos : (0 : Rat) < q.den)]
      have hn : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
      have hcast : (q.num : Rat) ≤ ((q.num.natAbs : Int) : Rat) := Int.cast_le.mpr hn
      rw [Int.cast_natCast] at hcast
      exact le_trans hcast
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast q.den_pos))

private theorem of_mkRat {z : Int} {d : Nat} (hd : d ≠ 0)
    (hn : bitLen z.natAbs ≤ b) (h : bitLen d ≤ b) : RatBits (mkRat z d) b := by
  rw [RatBits, Rat.num_mkRat, Rat.den_mkRat, ite_eq_right hd, ite_eq_right hd]
  exact ⟨(bitLen_mono (Int.natAbs_ediv_le_natAbs _ _)).trans hn,
    (bitLen_mono (Nat.div_le_self _ _)).trans h⟩

private theorem mul (hq : RatBits q a) (hr : RatBits r b) : RatBits (q * r) (a + b) := by
  rw [Rat.mul_eq_mkRat]
  apply of_mkRat (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) _ (bitLen_mul hq.2 hr.2)
  rw [Int.natAbs_mul]
  exact bitLen_mul hq.1 hr.1

private theorem add (hq : RatBits q a) (hr : RatBits r b) : RatBits (q + r) (a + b + 1) := by
  rw [Rat.add_def']
  apply of_mkRat (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) _
    (Nat.le_succ_of_le (bitLen_mul hq.2 hr.2))
  apply le_trans (bitLen_mono (Int.natAbs_add_le _ _))
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.mul_comm r.num.natAbs]
  exact bitLen_add (bitLen_mul hq.1 hr.2) (bitLen_mul hq.2 hr.1)

private theorem sub (hq : RatBits q a) (hr : RatBits r b) : RatBits (q - r) (a + b + 1) := by
  rw [sub_eq_add_neg]
  apply hq.add
  rwa [RatBits, Rat.neg_num, Rat.neg_den, Int.natAbs_neg]

private theorem inv (hq : RatBits q a) : RatBits q⁻¹ a := by
  rw [RatBits, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  constructor
  · have hs : q.num.sign.natAbs ≤ 1 := by
      rcases q.num.sign_trichotomy with h | h | h <;> rw [h] <;> decide
    apply le_trans (bitLen_mono _) hq.2
    simpa using Nat.mul_le_mul_right q.den hs
  · split
    · exact (show bitLen 1 ≤ bitLen q.den from Nat.succ_pos _).trans hq.2
    · exact hq.1

private theorem div (hq : RatBits q a) (hr : RatBits r b) : RatBits (q / r) (a + b) := by
  rw [div_eq_mul_inv]
  exact hq.mul hr.inv

private theorem one : RatBits 1 1 := by unfold RatBits bitLen; decide

private theorem pow (hq : RatBits q a) (k : Nat) : RatBits (q ^ k) (a * k + 1) := by
  induction k with
  | zero => simpa using one
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (ih.mul hq).mono (by omega)

private theorem prod (l : List Rat) (h : ∀ q ∈ l, RatBits q b) :
    RatBits l.prod (b * l.length + 1) := by
  induction l with
  | nil => simpa using one
  | cons q l ih =>
    rw [List.prod_cons, List.length_cons, Nat.mul_succ]
    exact ((h q List.mem_cons_self).mul
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))).mono (by omega)

private theorem sum {ι : Type} [Fintype ι] {n : Nat} (f : ι → Rat)
    (hn : Fintype.card ι ≤ n) (h : ∀ i, RatBits (f i) b) :
    RatBits (∑ i, f i) ((b + 1) * n + 1) := by
  classical
  have aux (s : Finset ι) : RatBits (∑ i ∈ s, f i) ((b + 1) * s.card + 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.mul_zero, Nat.zero_add]
      unfold RatBits bitLen; decide
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ]
      exact ((h i).add ih).mono (by omega)
  exact (aux Finset.univ).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)

end RatBits

/-- Bit allowance for individual gadget parameters before forming prefix products. -/
private def localBudget (n b : Nat) := 20 * (n + b + 10)

private def pendantBudget (n b : Nat) :=
  localBudget n b * n + 5 * localBudget n b + 2

private def baseBudget (n b : Nat) :=
  (2 * pendantBudget n b + 3) * n + localBudget n b + 11

/-- Polynomial componentwise output bound. The prefix product, common base sum,
and scaling sum each contribute at most one factor of the vertex bound. -/
def bitBudget (n b : Nat) : Nat :=
  let s := pendantBudget n b + baseBudget n b
  s + ((s + 1) * n + 3)

private theorem prefixBits (inst : MCSumInstance) {n a : Nat} (hn : inst.numVerts ≤ n)
    (h : ∀ d : Nat, d ≤ inst.W → RatBits (quadPoly (eps inst * d)) a)
    (i : Fin inst.k) (p : Nat) : RatBits (prefixProd inst i p) (a * n + 1) := by
  unfold prefixProd
  apply RatBits.mono (RatBits.prod _ (b := a) ?_)
  · rw [List.length_map, List.length_take]
    apply Nat.add_le_add_right (Nat.mul_le_mul_left _ _)
    have hi : (inst.gaps i).length ≤ ∑ j : Fin inst.k, (inst.gaps j).length :=
      Finset.single_le_sum (f := fun j => (inst.gaps j).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    unfold MCSumInstance.numVerts at hn
    omega
  · intro q hq
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hd)
    exact h _ (by exact_mod_cast gap_le_W inst i j)

theorem scaledBits (inst : MCSumInstance) (n b : Nat) (hn : inst.numVerts ≤ n)
    (hb : 1 ≤ b) (hw : inst.W < 2 ^ b) :
    (∀ v, bitLen (scaledBaseNat inst v) ≤ bitBudget n b ∧
      RatBits (scaledSel inst v) (bitBudget n b)) ∧
    RatBits (scaledCapU inst) (bitBudget n b) := by
  let a := localBudget n b
  let d := pendantBudget n b
  let c := baseBudget n b
  let s := d + c
  have ha : a = 20 * (n + b + 10) := rfl
  have hd : d = a * n + 5 * a + 2 := rfl
  have hc : c = (2 * d + 3) * n + a + 11 := rfl
  have h1 := RatBits.one
  have h2 : RatBits 2 2 := by unfold RatBits bitLen; decide
  have h4 : RatBits 4 3 := by unfold RatBits bitLen; decide
  have h100 : RatBits 100 7 := by unfold RatBits bitLen; decide
  have h200 : RatBits 200 8 := by unfold RatBits bitLen; decide
  have h1000 : RatBits 1000 10 := by unfold RatBits bitLen; decide
  have hnat (m : Nat) (hm : m ≤ inst.W) : RatBits (m : Rat) b :=
    RatBits.natCast (bitLen_of_lt hb (hm.trans_lt hw))
  have hW := hnat inst.W le_rfl
  have hT := hnat inst.target inst.hT
  have hv : RatBits (inst.numVerts : Rat) (n + 1) :=
    RatBits.natCast (bitLen_of_lt (Nat.succ_pos _)
      ((Nat.lt_succ_of_le hn).trans Nat.lt_two_pow_self))
  have hk : inst.k ≤ n := by unfold MCSumInstance.numVerts at hn; omega
  have hpow := (h4.pow inst.k).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1)
  have he := h1.div (h1000.mul ((h1.add hW).pow 3))
  change RatBits (eps inst) _ at he
  have hq := ((h1000.mul (hv.add h1)).mul hpow).div (he.pow 2)
  change RatBits (Q inst) _ at hq
  have hQ : RatBits (Q inst) a := hq.mono (by omega)
  have hH : RatBits (H inst) a := (hpow.div hq).mono (by omega)
  have hx : RatBits (xVal inst) a := (he.div (h100.mul hq)).mono (by omega)
  have hg : RatBits (gamma inst) a := by
    have h := (h1000.mul (hv.add h1)).mul (h1.add ((h200.mul hq).mul hW))
    exact ((he.pow 2).div h).mono (by omega)
  have hcap : RatBits (capU inst) a := by
    have h := h1.sub (((he.pow 2).mul (hT.pow 2)).div h2)
    exact (h.add ((he.pow 2).div h4)).mono (by omega)
  have halpha : RatBits (alpha inst) a := (he.mul (h1.sub (he.mul hT))).mono (by omega)
  have ht (m : Nat) (hm : m ≤ inst.W) : RatBits (quadPoly (eps inst * m)) a := by
    have h := he.mul (hnat m hm)
    exact ((h1.sub h).add ((h.pow 2).div h2)).mono (by omega)
  have hgap (i : Fin inst.k) (j : Fin (inst.gaps i).length) : (inst.gaps i).get j ≤ inst.W :=
    by exact_mod_cast gap_le_W inst i j
  have hblk (i : Fin inst.k) (j : Fin (inst.gaps i).length) : RatBits (blkT inst i j) a :=
    ht _ (hgap i j)
  have hA (i : Fin inst.k) (j : Fin (inst.gaps i).length) :
      RatBits (blkAVal inst i j) (a * n + 4 * a + 2) := by
    have h := (halpha.mul (hnat _ (hgap i j))).div (hx.mul (prefixBits inst hn ht i j.val))
    exact (h.sub (hblk i j)).mono (by omega)
  have hpend (v : GadgetRel inst) : RatBits (pendantQ inst v) d := by
    cases v with
    | gate1 => exact hQ.mono (by omega)
    | gate2 => exact hg.mono (by omega)
    | blkA i j => exact (hA i j).mono (by omega)
    | blkB i j => exact ((hblk i j).div (hA i j)).mono (by omega)
    | _ => exact h1.mono (by omega)
  have hcard := (card_gadgetRel inst).le.trans hn
  have hbase : bitLen (BNat inst) ≤ c := by
    have hsum := RatBits.sum (fun v => pendantQ inst v + 1 / pendantQ inst v) hcard
      (b := 2 * d + 2) fun v => ((hpend v).add (h1.div (hpend v))).mono (by omega)
    rw [show 2 * d + 2 + 1 = 2 * d + 3 by omega] at hsum
    exact (h100.mul ((h1.add hQ).add hsum)).ceil.trans (by omega)
  have hB : RatBits (B inst) c := RatBits.natCast hbase
  have hs (v : GadgetRel inst) : RatBits (unscaledSel inst v) s := by
    cases v with
    | hub => exact h1.mono (by omega)
    | hubSeed => exact (hH.div hB).mono (by omega)
    | sel _ => exact ((h1.div h4).div hx).mono (by omega)
    | selSeed _ => exact (hx.div hB).mono (by omega)
    | gate1 => exact (hpend .gate1).div hB
    | gate2 => exact (hpend .gate2).div hB
    | blkA i j => exact (hpend (.blkA i j)).div hB
    | blkB i j => exact (hpend (.blkB i j)).div hB
  have hL : bitLen (LNat inst) ≤ (s + 1) * n + 3 := by
    exact (h1.add (RatBits.sum (unscaledSel inst) hcard hs)).ceil.trans (by omega)
  have hscale : RatBits (LScale inst) ((s + 1) * n + 3) := RatBits.natCast hL
  have hscaled (v : GadgetRel inst) : bitLen (scaledBaseNat inst v) ≤ bitBudget n b := by
    have hu : bitLen (unscaledBaseNat inst v) ≤ c := by
      have hu1 : bitLen 1 ≤ c :=
        (show bitLen 1 ≤ bitLen (BNat inst) from Nat.succ_pos _).trans hbase
      cases v <;> first | exact hbase | exact hu1
    change bitLen (LNat inst * unscaledBaseNat inst v) ≤ s + ((s + 1) * n + 3)
    exact (bitLen_mul hL hu).trans (by omega)
  refine ⟨fun v => ⟨hscaled v, (hs v).div hscale⟩, ?_⟩
  change RatBits _ (s + ((s + 1) * n + 3))
  exact (hscale.mul hcap).mono (by omega)

/-! ## Exact affordable matching budget -/

/-- The matching consists exactly of the embedded hub and selector cherries. -/
structure ExactBudget {R : Type} [Fintype R] [DecidableEq R] (p : Problem R)
    [DecidableRel p.Adj] (U : Rat) (I : MCSumInstance) (f : GadgetRel I ↪ R) : Prop where
  achieved : ∃ M, M.length = I.k + 1 ∧ AffordableMatching p Finset.univ U M ∧
    ∀ e, e ∈ M ↔ ∃ d, IsSeedEdge I d ∧ e = d.map f
  upper : ∀ M, AffordableMatching p Finset.univ U M → M.length ≤ I.k + 1
  universal : ∀ t, IsValidPlan p t → COut p t < U → (cherries t).length ≤ I.k + 1

instance (inst : MCSumInstance) : DecidableRel (scaledProblem inst).Adj := by
  change DecidableRel (@gadgetAdj inst)
  infer_instance

private theorem budget_scale (inst : MCSumInstance) {S : Finset (GadgetRel inst)}
    {r : GadgetRel inst} (h : TreeSubtreeAt S r) :
    (scaledProblem inst).card S = LScale inst * (unscaledProblem inst).card S := by
  change factorizedCard (scaledBase inst) (scaledSel inst) S = _
  rw [show scaledBase inst = fun v => LScale inst * unscaledBase inst v from
    funext (scaledBase_eq inst)]
  exact factorizedCard_scale _ _ (LScale_pos inst).ne' h

/-- Taking every block before the gate leaves the full root after the two gate steps. -/
private theorem budget_root (inst : MCSumInstance) :
    (scaledProblem inst).card Finset.univ ≤ LScale inst * gamma inst := by
  let choice := fun i => (inst.gaps i).length
  obtain ⟨hs, _, _, ht, hc, _⟩ := hubPrefix_spec inst choice (fun _ => le_rfl) inst.k le_rfl
  rw [hs] at ht hc
  have h1 := card_insert_child inst ht (v := .gate1) (p := .hub)
    (by simp [hubPrefixSet, inHubPrefix]) rfl ht.1
  have h2 := card_insert_child inst h1.1 (v := .gate2) (p := .gate1)
    (by simp [hubPrefixSet, inHubPrefix]) rfl (Finset.mem_insert_self _ _)
  have hall : insert .gate2 (insert .gate1 (hubPrefixSet inst choice inst.k)) = Finset.univ := by
    ext v; cases v <;> simp [hubPrefixSet, inHubPrefix, choice]
  rw [← hall, budget_scale inst h2.1, h2.2, h1.2, hc, qMult_gate1, qMult_gate2]
  apply mul_le_mul_of_nonneg_left _ (LScale_pos inst).le
  apply mul_le_of_le_one_left (gamma_pos inst).le
  rw [mul_comm _ (Q inst), ← mul_assoc, ← mul_assoc, Q_mul_H_mul_r_pow, one_mul]
  exact Finset.prod_le_one₀
    (fun i _ => by linarith [(prefixProd_bounds inst i (choice i)).1])
    (fun i _ => (prefixProd_bounds inst i (choice i)).2)

private theorem budget_slack (inst : MCSumInstance) :
    (scaledProblem inst).card Finset.univ + (inst.k + 1) • (LScale inst * H inst) <
      scaledCapU inst := by
  have hg : gamma inst ≤ H inst := by
    rw [H_eq]; unfold gamma
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    apply le_mul_of_one_le_right (by positivity)
    have := Q_pos inst
    exact le_add_of_nonneg_right (by positivity)
  have hk : (inst.k : Rat) + 1 ≤ inst.numVerts := by
    have h : inst.k + 1 ≤ inst.numVerts := by unfold MCSumInstance.numVerts; omega
    exact_mod_cast h
  have hh : ((inst.numVerts : Rat) + 1) * H inst = eps inst ^ 2 / 1000 := by
    rw [H_eq]; field_simp
  have he : eps inst ^ 2 / 1000 < capU inst := by
    nlinarith [eps_pos inst, eps_le_one_div_1000 inst, capU_gt_half inst]
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  refine lt_of_le_of_lt (add_le_add_left (budget_root inst) _) ?_
  rw [show LScale inst * gamma inst + ((inst.k : Rat) + 1) * (LScale inst * H inst) =
    LScale inst * (gamma inst + ((inst.k : Rat) + 1) * H inst) by ring]
  apply mul_lt_mul_of_pos_left _ (LScale_pos inst)
  linarith [mul_le_mul_of_nonneg_right hk (H_pos inst).le]

private theorem budget_inventory (inst : MCSumInstance) :
    ∃ M : List (Finset (GadgetRel inst)), M.length = inst.k + 1 ∧ M.Pairwise Disjoint ∧
      ∀ e, e ∈ M ↔ IsSeedEdge inst e := by
  let s : Fin inst.k → Finset (GadgetRel inst) := fun i => {.sel i, .selSeed i}
  refine ⟨{.hub, .hubSeed} :: Finset.univ.toList.map s, by simp, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_map]
    constructor
    · intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      simp [s, Finset.disjoint_left]
    · refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.mp Finset.univ.nodup_toList)
      intro i j hij
      simp [s, Finset.disjoint_left, hij]
  · intro e; simp [IsSeedEdge, s, eq_comm]

private theorem budget_seed (inst : MCSumInstance) (e : Finset (GadgetRel inst))
    (h : IsSeedEdge inst e) : EdgeWithin (scaledProblem inst) Finset.univ e ∧
      (scaledProblem inst).card e ≤ LScale inst * H inst := by
  rcases h with rfl | ⟨i, rfl⟩
  · refine ⟨⟨.hub, by simp, .hubSeed, by simp, by simp, Or.inl rfl, rfl⟩, ?_⟩
    rw [Finset.pair_comm, budget_scale inst
      (treeSubtreeAt_pair_of_parent inst (v := .hubSeed) (p := .hub) rfl),
      Finset.pair_comm, card_hub_hubSeed]
  · refine ⟨⟨.sel i, by simp, .selSeed i, by simp, by simp, Or.inl rfl, rfl⟩, ?_⟩
    rw [Finset.pair_comm, budget_scale inst
      (treeSubtreeAt_pair_of_parent inst (v := .selSeed i) (p := .sel i) rfl),
      Finset.pair_comm, card_sel_selSeed]
    exact mul_le_mul_of_nonneg_left (xVal_le_H inst) (LScale_pos inst).le

private theorem budget_cheap (inst : MCSumInstance) (e : Finset (GadgetRel inst))
    (hedge : EdgeWithin (scaledProblem inst) Finset.univ e)
    (hcost : (scaledProblem inst).card e < 2 * LScale inst) : IsSeedEdge inst e := by
  obtain ⟨v, w, hp, rfl⟩ : ∃ v w, parent v = some w ∧ e = {v, w} := by
    obtain ⟨a, _, b, _, _, h | h, rfl⟩ := hedge
    · exact ⟨b, a, h, Finset.pair_comm _ _⟩
    · exact ⟨a, b, h, rfl⟩
  rw [budget_scale inst (treeSubtreeAt_pair_of_parent inst hp), mul_comm 2] at hcost
  have hne : v ≠ w := fun h => (depth_parent_lt hp).ne (congrArg depth h.symm)
  refine cherry_isSeedEdge_of_lt_two inst (t := .join (.leaf v) (.leaf w)) (by simp [hne])
    ⟨⟨v, by simp, w, by simp, .inr hp⟩, trivial, trivial⟩ ?_ (List.mem_cons_self)
  simpa using lt_of_mul_lt_mul_left hcost (LScale_pos inst).le

/-- Moving the seeds along an embedding preserves both budget bounds if the root and
    seed charges are unchanged and no other edge can be cheap. -/
theorem embedBudget (inst : MCSumInstance) {R : Type} [Fintype R] [DecidableEq R]
    (p : Problem R) [DecidableRel p.Adj] (f : GadgetRel inst ↪ R)
    (nn : ∀ S, 0 ≤ p.card S)
    (root : p.card Finset.univ = (scaledProblem inst).card Finset.univ)
    (seeds : ∀ e, IsSeedEdge inst e → EdgeWithin p Finset.univ (e.map f) ∧
      p.card (e.map f) = (scaledProblem inst).card e)
    (cheap : ∀ e, EdgeWithin p Finset.univ e → p.card e < 2 * LScale inst →
      ∃ d, IsSeedEdge inst d ∧ e = d.map f)
    (U : Rat) (lo : scaledCapU inst ≤ U) (hi : U ≤ 2 * LScale inst) :
    ExactBudget p U inst f := by
  obtain ⟨D, hlen, hdis, hmem⟩ := budget_inventory inst
  let M := D.map (fun d => d.map f)
  have hM : M.length = inst.k + 1 := by simp [M, hlen]
  have hbound : ∀ e ∈ M, EdgeWithin p Finset.univ e ∧ p.card e ≤ LScale inst * H inst := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have hs := (hmem d).mp hd
    exact ⟨(seeds d hs).1, (seeds d hs).2.le.trans (budget_seed inst d hs).2⟩
  have hslack : p.card Finset.univ + (inst.k + 1) • (LScale inst * H inst) < U := by
    rw [root]; exact (budget_slack inst).trans_le lo
  have ha : AffordableMatching p Finset.univ U M := by
    refine ⟨List.pairwise_map.mpr (hdis.imp fun h => (Finset.disjoint_map f).mpr h), ?_, ?_⟩
    · intro e he
      obtain ⟨hedge, hle⟩ := hbound e he
      refine mem_activeEdges.mpr ⟨hedge, lt_of_le_of_lt (add_le_add_right (hle.trans ?_) _) hslack⟩
      rw [succ_nsmul]
      exact le_add_of_nonneg_left (nsmul_nonneg (mul_nonneg (LScale_pos inst).le (H_pos inst).le) _)
    · refine lt_of_le_of_lt (add_le_add_right ?_ _) hslack
      rw [← hM, ← List.length_map (f := p.card)]
      apply List.sum_le_length_nsmul
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact (hbound e he).2
  have hmax : ∀ N, AffordableMatching p Finset.univ U N → N.length ≤ inst.k + 1 := by
    intro N hN
    have hsub : N ⊆ M := by
      intro e he
      obtain ⟨hedge, hlt⟩ := mem_activeEdges.mp (hN.2.1 e he)
      obtain ⟨d, hd, rfl⟩ := cheap e hedge (by linarith [nn Finset.univ])
      exact List.mem_map_of_mem ((hmem d).mpr hd)
    have hnod : N.Nodup := by
      refine List.nodup_iff_pairwise_ne.mpr (hN.1.imp_of_mem ?_)
      rintro e _ he _ hdis rfl
      obtain ⟨a, _, b, _, _, _, rfl⟩ := (hbound e (hsub he)).1
      exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    exact (hnod.length_le_of_subset hsub).trans_eq hM
  refine ⟨⟨M, hM, ha, ?_⟩, hmax, ?_⟩
  · intro e; simp only [M, List.mem_map, hmem, eq_comm]
  intro t ht hcost
  have hsize : 3 ≤ (Finset.univ : Finset R).card := by
    rw [Finset.card_univ]
    apply le_trans _ (Fintype.card_le_of_injective f f.injective)
    rw [card_gadgetRel]; unfold MCSumInstance.numVerts; omega
  obtain ⟨N, hN, haN⟩ := exists_affordableMatching_of_cherryCount nn hsize
    (on_univ_iff_valid.mpr ht) hcost le_rfl
  exact hN ▸ hmax N haN

/-- The original scaled gadget has exact budget `k + 1` throughout the cap interval. -/
theorem scaledBudget (inst : MCSumInstance) (U : Rat)
    (lo : scaledCapU inst ≤ U) (hi : U ≤ 2 * LScale inst) :
    ExactBudget (scaledProblem inst) U inst (Function.Embedding.refl _) := by
  refine embedBudget inst _ (Function.Embedding.refl _) ?_ rfl ?_ ?_ U lo hi
  · intro S
    change 0 ≤ factorizedCard (scaledBase inst) (scaledSel inst) S
    unfold factorizedCard
    exact mul_nonneg (Finset.prod_nonneg fun v _ => by unfold scaledBase; positivity)
      (Finset.prod_nonneg fun v _ => (scaledSel_mem_Ioc inst v).1.le)
  · intro e he; rw [Finset.map_refl]; exact ⟨(budget_seed inst e he).1, rfl⟩
  · intro e he hc; exact ⟨e, budget_cheap inst e he hc, Finset.map_refl.symm⟩

/-! ## Neutral port expansion -/

section Ports

abbrev PortRel (inst : MCSumInstance) := GadgetRel inst ⊕ Fin inst.k

variable {inst : MCSumInstance}

def prevPort (i : Fin inst.k) : PortRel inst :=
  if h : i.val = 0 then .inl .hub else .inr ⟨i.val - 1, by omega⟩

def lastPort (inst : MCSumInstance) : Fin inst.k := ⟨inst.k - 1, by have := inst.hk; omega⟩

def oldParent (v : GadgetRel inst) : Option (PortRel inst) :=
  match v with
  | .gate1 => some (.inr (lastPort inst))
  | .sel i => some (.inr i)
  | _ => (parent v).map Sum.inl

def portParent : PortRel inst → Option (PortRel inst)
  | .inl v => oldParent v
  | .inr i => some (prevPort i)

def portAdj (u v : PortRel inst) := portParent v = some u

instance : DecidableRel (@portAdj inst) := by intro u v; unfold portAdj; infer_instance

/-- A common denominator guard keeps even a disconnected support containing ports
but not the hub unaffordable. The directed multiplier of every port is still one. -/
def portBase (I : MCSumInstance) : Nat :=
  scaledBaseNat I .hub * ∏ v, (scaledSel I v).den

theorem portBase_ge (I : MCSumInstance) : 1 ≤ portBase I :=
  Nat.mul_pos (scaledBaseNat_ge_one I .hub) (Finset.prod_pos fun _ _ => Rat.den_pos _)

def portBaseNat : PortRel inst → Nat
  | .inl v => scaledBaseNat inst v
  | .inr _ => portBase inst

def portSel : PortRel inst → Rat
  | .inl v => scaledSel inst v
  | .inr _ => 1 / (portBase inst : Rat)

theorem portBaseNat_ge (v : PortRel inst) : 1 ≤ portBaseNat v := by
  cases v with
  | inl v => exact scaledBaseNat_ge_one inst v
  | inr _ => exact portBase_ge inst

theorem portSel_bounds (v : PortRel inst) : 0 < portSel v ∧ portSel v ≤ 1 := by
  cases v with
  | inl v => exact scaledSel_mem_Ioc inst v
  | inr _ =>
    have hb : (1 : Rat) ≤ portBase inst := by exact_mod_cast portBase_ge inst
    exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr hb⟩

def portInside (S : Finset (PortRel inst)) (v : PortRel inst) : Bool :=
  match portParent v with
  | none => false
  | some p => decide (p ∈ S)

/-- Floor-free product, indexed by child vertices of the rooted port tree. -/
def subcubicProblem (I : MCSumInstance) : Problem (PortRel I) where
  Adj := portAdj
  card S := (∏ v ∈ S, (portBaseNat v : Rat)) *
    (∏ v ∈ S.filter (fun v => portInside S v = true), portSel v)

instance : DecidableRel (subcubicProblem inst).Adj := by
  change DecidableRel (@portAdj inst)
  infer_instance

theorem port_nonneg (S : Finset (PortRel inst)) : 0 ≤ (subcubicProblem inst).card S := by
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.prod_nonneg fun v _ => (portSel_bounds v).1.le)

def origFactor (S : Finset (PortRel inst)) (v : GadgetRel inst) : Rat :=
  scaledBase inst v * (if portInside S (.inl v) then scaledSel inst v else 1)

def portFactor (S : Finset (PortRel inst)) (i : Fin inst.k) : Rat :=
  if prevPort i ∈ S then 1 else (portBase inst : Rat)

theorem split_card (S : Finset (PortRel inst)) :
    (subcubicProblem inst).card S = (∏ v ∈ S.toLeft, origFactor S v) *
      ∏ i ∈ S.toRight, portFactor S i := by
  change (∏ v ∈ S, (portBaseNat v : Rat)) *
    (∏ v ∈ S.filter (fun v => portInside S v = true), portSel v) = _
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  let f := fun v : PortRel inst => (portBaseNat v : Rat) *
    (if portInside S v then portSel v else 1)
  have h := Finset.prod_disjSum S.toLeft S.toRight f
  rw [Finset.toLeft_disjSum_toRight] at h
  refine h.trans (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
  intro i _
  have hb : (portBase inst : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (portBase_ge inst)
  simp only [f, portInside, portParent, portBaseNat, portSel, portFactor, decide_eq_true_eq]
  split <;> simp [hb]

theorem portFactor_ge (S : Finset (PortRel inst)) (i : Fin inst.k) :
    1 ≤ portFactor S i := by
  unfold portFactor; split
  · exact le_rfl
  · exact_mod_cast portBase_ge inst

theorem origFactor_pos (S : Finset (PortRel inst)) (v : GadgetRel inst) :
    0 < origFactor S v := by
  have hb : 0 < scaledBase inst v := by
    unfold scaledBase; exact_mod_cast scaledBaseNat_ge_one inst v
  exact mul_pos hb (by split; exact (scaledSel_mem_Ioc inst v).1; exact one_pos)

theorem guard_bound (S : Finset (PortRel inst)) :
    2 * LScale inst ≤ (∏ v ∈ S.toLeft, origFactor S v) * (portBase inst : Rat) := by
  let D := fun v : GadgetRel inst => ((scaledSel inst v).den : Rat)
  have hd (v : GadgetRel inst) : 1 ≤ D v := by
    unfold D; exact_mod_cast (scaledSel inst v).den_pos
  have hden : 1 ≤ (∏ v ∈ S.toLeft, origFactor S v) * (∏ v, D v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ S.toLeft)
        (fun v _ => zero_le_one.trans (hd v)) (fun v _ _ => hd v))
      (Finset.prod_pos fun v _ => origFactor_pos S v).le)
    rw [← Finset.prod_mul_distrib]
    refine Finset.one_le_prod₀ fun v _ => ?_
    rw [origFactor, mul_assoc]
    have hb : 1 ≤ scaledBase inst v := by
      unfold scaledBase; exact_mod_cast scaledBaseNat_ge_one inst v
    apply one_le_mul_of_one_le_of_one_le hb
    split
    · have hpos := Rat.num_pos.mpr (scaledSel_mem_Ioc inst v).1
      have he := (div_eq_iff (show D v ≠ 0 by linarith [hd v])).mp
        (Rat.num_div_den (scaledSel inst v))
      rw [← he]
      exact_mod_cast (show 1 ≤ (scaledSel inst v).num by omega)
    · rw [one_mul]; exact hd v
  have hbase : 2 * LScale inst ≤ scaledBase inst .hub := by
    rw [scaledBase_eq, unscaledBase_hub, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [B_ge_100 inst]) (LScale_pos inst).le
  calc
    _ ≤ scaledBase inst .hub * ((∏ v ∈ S.toLeft, origFactor S v) * (∏ v, D v)) :=
      hbase.trans (le_mul_of_one_le_right (by unfold scaledBase; positivity) hden)
    _ = _ := by unfold portBase scaledBase D; push_cast; ring

theorem cheap_ports {S : Finset (PortRel inst)}
    (hc : (subcubicProblem inst).card S < 2 * LScale inst) :
    ∀ i, Sum.inr i ∈ S → Sum.inl GadgetRel.hub ∈ S := by
  have step (i : Fin inst.k) (hi : Sum.inr i ∈ S) : prevPort i ∈ S := by
    by_contra hn
    have hp : (portBase inst : Rat) ≤ ∏ j ∈ S.toRight, portFactor S j := by
      have hh := Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.singleton_subset_iff.mpr (Finset.mem_toRight.mpr hi))
        (fun j _ => zero_le_one.trans (portFactor_ge S j)) (fun j _ _ => portFactor_ge S j)
      rw [Finset.prod_singleton, portFactor, ite_eq_right_iff.mpr (fun h => (hn h).elim)] at hh
      exact hh
    rw [split_card] at hc
    exact hc.not_ge ((guard_bound S).trans
      (mul_le_mul_of_nonneg_left hp (Finset.prod_pos fun v _ => origFactor_pos S v).le))
  intro i hi
  by_contra hn
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S.toRight Fin.val ⟨i, Finset.mem_toRight.mpr hi⟩
  have hp := step j (Finset.mem_toRight.mp hj)
  unfold prevPort at hp
  split at hp
  · contradiction
  · have := hmin _ (Finset.mem_toRight.mpr hp); simp only at this; omega

theorem parent_project {v u : GadgetRel inst} (h : oldParent v = some (.inl u)) :
    parent v = some u := by
  cases v <;> simp [oldParent] at h <;> exact h

theorem parent_port {v : GadgetRel inst} {i : Fin inst.k} (h : oldParent v = some (.inr i)) :
    parent v = some .hub := by
  cases v <;> simp [oldParent] at h <;> rfl

theorem parent_lift {v u : GadgetRel inst} (h : parent v = some u) :
    oldParent v = some (.inl u) ∨ (u = .hub ∧ ∃ i, oldParent v = some (.inr i)) := by
  cases v <;> simp [oldParent, h] <;> simp [parent] at h <;> simp [h]

theorem scaled_as_prod (T : Finset (GadgetRel inst)) :
    (scaledProblem inst).card T = ∏ v ∈ T, scaledBase inst v *
      (if parentIn T v then scaledSel inst v else 1) := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]; rfl

theorem project_le {S : Finset (PortRel inst)}
    (hc : (subcubicProblem inst).card S < 2 * LScale inst) :
    (scaledProblem inst).card S.toLeft ≤ (subcubicProblem inst).card S := by
  rw [scaled_as_prod, split_card]
  refine le_trans ?_ (le_mul_of_one_le_right
    (Finset.prod_pos fun v _ => origFactor_pos S v).le (Finset.one_le_prod₀ fun i _ => portFactor_ge S i))
  apply Finset.prod_le_prod₀
  · intro v _; apply mul_nonneg (Nat.cast_nonneg _); split
    · exact (scaledSel_mem_Ioc inst v).1.le
    · exact zero_le_one
  intro v _
  have imp : portInside S (.inl v) = true → parentIn S.toLeft v = true := by
    simp only [portInside, portParent, parentIn]
    cases h : oldParent v with
    | none => simp
    | some p =>
      cases p with
      | inl u => simp [parent_project h]
      | inr i => simpa [parent_port h] using cheap_ports hc i
  unfold origFactor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  split <;> split <;> first | exact le_rfl | exact (scaledSel_mem_Ioc inst v).2 | grind

theorem saturated_card (S : Finset (PortRel inst))
    (hs : ∀ i, Sum.inr i ∈ S ↔ Sum.inl GadgetRel.hub ∈ S) :
    (subcubicProblem inst).card S = (scaledProblem inst).card S.toLeft := by
  have hp : (∏ i ∈ S.toRight, portFactor S i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hh := (hs i).mp (Finset.mem_toRight.mp hi)
    have ha : prevPort i ∈ S := by unfold prevPort; split; exact hh; exact (hs _).mpr hh
    simp [portFactor, ha]
  rw [split_card, hp, mul_one, scaled_as_prod]
  apply Finset.prod_congr rfl
  intro v _
  have he : portInside S (.inl v) = parentIn S.toLeft v := by
    cases v <;> simp [portInside, portParent, oldParent, parentIn, hs, parent]
    rename_i i j _
    rcases j with ⟨_ | n, hn⟩ <;> simp
  rw [origFactor, he]

instance portDecidableAdj (card : Finset (PortRel inst) → Rat) :
    DecidableRel (queryGraph (Problem.mk (@portAdj inst) card)).Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (portAdj x y ∨ portAdj y x))
  infer_instance

private def portChildren : PortRel inst → Finset (PortRel inst)
  | .inl .hub => {.inl .hubSeed, .inr ⟨0, inst.hk⟩}
  | .inr i => {.inl (.sel i), if h : i.val + 1 < inst.k then .inr ⟨i.val + 1, h⟩ else .inl .gate1}
  | .inl .gate1 => {.inl .gate2}
  | .inl (.sel i) => insert (.inl (.selSeed i))
      (if h : 0 < (inst.gaps i).length then {.inl (.blkA i ⟨0, h⟩)} else ∅)
  | .inl (.blkA i j) => {.inl (.blkB i j)}
  | .inl (.blkB i j) =>
      if h : j.val + 1 < (inst.gaps i).length then {.inl (.blkA i ⟨j.val + 1, h⟩)} else ∅
  | _ => ∅

private theorem portChildren_card (v : PortRel inst) : (portChildren v).card ≤ 2 := by
  rcases v with v | i
  · cases v <;> simp [portChildren] <;> split <;> simp
  · simp [portChildren]; split <;> simp

/-- Put the port spine strictly between the hub and all other original vertices. -/
private def portRank : PortRel inst → Nat
  | .inl .hub => 0
  | .inl v => inst.k + depth v
  | .inr i => i.val + 1

private theorem port_parent_spec (v : PortRel inst) :
    v = .inl .hub ∨ ∃ p, portParent v = some p ∧ portRank p < portRank v ∧ v ∈ portChildren p := by
  rcases v with v | ⟨_ | n, hn⟩
  · cases v with
    | blkA i j =>
      rcases j with ⟨_ | j, hj⟩ <;>
        simp [portParent, oldParent, parent, portRank, depth, portChildren, hj]
      omega
    | gate1 =>
      simp [portParent, oldParent, portRank, depth, portChildren, lastPort, inst.hk]
    | _ => simp [portParent, oldParent, parent, portRank, depth, portChildren]
  · simp [portParent, prevPort, portRank, portChildren]
  · simp [portParent, prevPort, portRank, portChildren, hn]

theorem port_tree (inst : MCSumInstance) (card : Finset (PortRel inst) → Rat) :
    (queryGraph (Problem.mk (@portAdj inst) card)).IsTree := by
  let G := queryGraph (Problem.mk (@portAdj inst) card)
  let root : PortRel inst := .inl .hub
  have reach (v : PortRel inst) : G.Reachable v root := by
    induction v using WellFounded.induction (measure portRank).wf with
    | h v ih =>
      rcases port_parent_spec v with rfl | ⟨p, hp, hlt, _⟩
      · exact Reachable.refl _
      have adj : G.Adj v p := ⟨fun h => (ne_of_lt hlt) (congrArg portRank h.symm), Or.inr hp⟩
      exact adj.reachable.trans (ih p hlt)
  have conn : G.Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  refine isTree_iff_connected_and_card.mpr ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  -- Each edge is covered by the parent edge of a non-root vertex.
  let e (v : PortRel inst) := s(v, (portParent v).getD root)
  have cover : G.edgeFinset ⊆ (Finset.univ.erase root).image e := by
    intro edge he
    induction edge using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp he
      have mem {a b : PortRel inst} (h : portParent a = some b) :
          s(a, b) ∈ (Finset.univ.erase root).image e := by
        have hne : a ≠ root := by rintro rfl; contradiction
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by simp [e, h]⟩
      rcases hxy.2 with h | h
      · rw [Sym2.eq_swap]; exact mem h
      · exact mem h
  have bound := Nat.add_le_add_right ((Finset.card_le_card cover).trans Finset.card_image_le) 1
  rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ] at bound
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card] using bound

theorem port_degree (inst : MCSumInstance) (card : Finset (PortRel inst) → Rat) (v : PortRel inst) :
    (queryGraph (Problem.mk (@portAdj inst) card)).degree v ≤ 3 := by
  let G := queryGraph (Problem.mk (@portAdj inst) card)
  have cover : G.neighborFinset v ⊆ insert ((portParent v).getD v) (portChildren v) := by
    intro w hw
    have h := (G.mem_neighborFinset v w).mp hw
    rcases h.2 with hwv | hvw
    · change portParent w = some v at hwv
      rcases port_parent_spec w with rfl | ⟨p, hp, _, hchild⟩
      · contradiction
      obtain rfl := Option.some.inj (hp.symm.trans hwv)
      exact Finset.mem_insert_of_mem hchild
    · change portParent v = some w at hvw
      simp [hvw]
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (portChildren_card v) 1))

private theorem glueOn {R : Type} [Fintype R] [DecidableEq R] {p : Problem R}
    {S T : Finset R} {l r : JoinTree R} (hl : On p S l) (hr : On p T r)
    (hd : Disjoint S T) (hc : HasCrossingEdge p S T) : On p (S ∪ T) (.join l r) := by
  rcases hl with ⟨rfl, hnl, hcl⟩
  rcases hr with ⟨rfl, hnr, hcr⟩
  refine ⟨leafSet_join l r, List.nodup_append.mpr ⟨hnl, hnr, ?_⟩, hc, hcl, hcr⟩
  rintro a ha _ hb rfl
  exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)

def Anchored (S : Finset (PortRel inst)) :=
  ∀ i, Sum.inr i ∈ S → Sum.inl GadgetRel.hub ∈ S

private theorem contract_edge {S T : Finset (PortRel inst)} (hs : Anchored S) (ht : Anchored T)
    (hd : Disjoint S T) {x y : PortRel inst} (hx : x ∈ S) (hy : y ∈ T)
    (h : portParent y = some x) : HasCrossingEdge (scaledProblem inst) S.toLeft T.toLeft := by
  cases y with
  | inl v =>
    cases x with
    | inl u => exact ⟨u, Finset.mem_toLeft.mpr hx, v, Finset.mem_toLeft.mpr hy, .inl (parent_project h)⟩
    | inr i => exact ⟨.hub, Finset.mem_toLeft.mpr (hs i hx), v, Finset.mem_toLeft.mpr hy,
        .inl (parent_port h)⟩
  | inr i =>
    have he : prevPort i = x := Option.some.inj h
    subst x
    exfalso; apply Finset.disjoint_left.mp hd _ (ht i hy)
    unfold prevPort at hx; split at hx; exact hx; exact hs _ hx

/-- Delete singleton ports and suppress unary joins. An internal child containing
a port also contains the hub, so each surviving join still has a crossing edge. -/
theorem contract_plan {t : JoinTree (PortRel inst)} (hn : t.leaves.Nodup)
    (hnc : NoCrossProducts (subcubicProblem inst) t)
    (hc : COut (subcubicProblem inst) t < 2 * LScale inst) :
    t.leafSet.toLeft = ∅ ∨ (Anchored t.leafSet ∧ ∃ u, On (scaledProblem inst) t.leafSet.toLeft u ∧
      COut (scaledProblem inst) u ≤ COut (subcubicProblem inst) t) := by
  induction t with
  | leaf v =>
    cases v with
    | inl v =>
      refine .inr ⟨by simp [Anchored], .leaf v, ⟨?_, by simp, trivial⟩, le_rfl⟩
      ext; simp
    | inr i => left; ext; simp
  | join l r ihl ihr =>
    have nn := port_nonneg (l.leafSet ∪ r.leafSet)
    have nl := costNonneg _ (@port_nonneg inst) l
    have nr := costNonneg _ (@port_nonneg inst) r
    rw [COut_join] at hc ⊢
    have hcard : (subcubicProblem inst).card (l.leafSet ∪ r.leafSet) < 2 * LScale inst := by linarith
    obtain ⟨hcross, hcl, hcr⟩ := hnc
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
    rw [leafSet_join, Finset.toLeft_union]
    rcases ihl hnl hcl (by linarith) with hl | ⟨ha, u, hu, huc⟩ <;>
      rcases ihr hnr hcr (by linarith) with hr | ⟨hb, w, hw, hwc⟩
    · left; simp [hl, hr]
    · right; rw [hl, Finset.empty_union]
      exact ⟨cheap_ports hcard, w, hw, by linarith⟩
    · right; rw [hr, Finset.union_empty]
      exact ⟨cheap_ports hcard, u, hu, by linarith⟩
    · have hd := children_leafSets_disjoint l r hn
      have hd' : Disjoint l.leafSet.toLeft r.leafSet.toLeft := Finset.disjoint_left.mpr
        fun _ hx hy => Finset.disjoint_left.mp hd (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      have hx : HasCrossingEdge (scaledProblem inst) l.leafSet.toLeft r.leafSet.toLeft := by
        obtain ⟨x, hx, y, hy, h | h⟩ := hcross
        · exact contract_edge ha hb hd hx hy h
        · obtain ⟨a, ha', b, hb', hab⟩ := contract_edge hb ha hd.symm hy hx h
          exact ⟨b, hb', a, ha', hab.symm⟩
      right; refine ⟨cheap_ports hcard, .join u w, glueOn hu hw hd' hx, ?_⟩
      rw [COut_join, hu.1, hw.1, ← Finset.toLeft_union]
      exact add_le_add (add_le_add (project_le hcard) huc) hwc

theorem port_sound {t : JoinTree (PortRel inst)} (ht : IsValidPlan (subcubicProblem inst) t)
    (hc : COut (subcubicProblem inst) t < scaledCapU inst) : inst.HasSolution := by
  have hi : scaledCapU inst < 2 * LScale inst := by
    unfold scaledCapU; rw [mul_comm]; exact mul_lt_mul_of_pos_right (capU_lt_two inst) (LScale_pos inst)
  have h := contract_plan ht.1.1 ht.2 (hc.trans hi)
  rw [ht.1.2, Finset.toLeft_univ] at h
  rcases h with h | ⟨_, u, hu, huc⟩
  · exact absurd (h ▸ Finset.mem_univ (GadgetRel.hub (inst := inst))) (Finset.notMem_empty _)
  exact (theorem_3_1_reduction inst).2.2.2.2.1.mpr
    ⟨u, on_univ_iff_valid.mp hu, huc.trans_lt hc⟩

private theorem seed_projection (e : Finset (GadgetRel inst)) :
    (e.map (Function.Embedding.inl (β := Fin inst.k))).toLeft = e := by
  ext; simp

theorem portBudget (I : MCSumInstance) (U : Rat)
    (lo : scaledCapU I ≤ U) (hi : U ≤ 2 * LScale I) :
    ExactBudget (subcubicProblem I) U I Function.Embedding.inl := by
  refine embedBudget I _ Function.Embedding.inl port_nonneg ?_ ?_ ?_ U lo hi
  · rw [saturated_card _ (by simp), Finset.toLeft_univ]
  · intro e he
    constructor
    · rcases he with rfl | ⟨i, rfl⟩
      · exact ⟨.inl .hub, by simp, .inl .hubSeed, by simp, by simp, Or.inl rfl, by simp⟩
      · exact ⟨.inl (.sel i), by simp, .inl (.selSeed i), by simp, by simp, Or.inl rfl, by simp⟩
    · rcases he with rfl | ⟨i, rfl⟩
      · rw [split_card, show (({GadgetRel.hub, .hubSeed} : Finset (GadgetRel I)).map
          (Function.Embedding.inl (β := Fin I.k))).toRight = ∅ by ext; simp,
          Finset.prod_empty, mul_one, seed_projection, scaled_as_prod]
        simp [origFactor, portInside, portParent, oldParent, parentIn, parent]
      · rw [saturated_card _ (by simp), seed_projection]
  · intro e hedge hc
    have hd := (project_le hc).trans_lt hc
    have impossible (h : e.toLeft = {.hub}) : False := by
      rw [h, scaled_as_prod, Finset.prod_singleton] at hd
      simp only [parentIn, parent, Bool.false_eq_true, ↓reduceIte, mul_one,
        scaledBase_eq, unscaledBase_hub] at hd
      exact hd.not_ge (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [B_ge_100 I]) (LScale_pos I).le)
    obtain ⟨x, _, y, _, hn, hxy, rfl⟩ := hedge
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have he : EdgeWithin (scaledProblem I) Finset.univ {a, b} := by
          refine ⟨a, by simp, b, by simp, fun h => hn (by rw [h]), ?_, rfl⟩
          rcases hxy with hh | hh
          · exact .inl (parent_project hh)
          · exact .inr (parent_project hh)
        have ht : ({Sum.inl a, Sum.inl b} : Finset (PortRel I)).toLeft = {a, b} := by ext; simp
        rw [ht] at hd
        exact ⟨{a, b}, budget_cheap I _ he hd, by simp⟩
      | inr i =>
        have ha := cheap_ports hc i (by simp)
        simp at ha; subst a; exact False.elim (impossible (by ext; simp))
    | inr i =>
      have ha := cheap_ports hc i (by simp)
      cases y with
      | inl b => simp at ha; subst b; exact False.elim (impossible (by ext; simp))
      | inr j => simp at ha

/-! ## Expanding the fixed-order witness -/

def hubCherry (I : MCSumInstance) : JoinTree (GadgetRel I) :=
  .join (.leaf .hub) (.leaf .hubSeed)

def portSpine (I : MCSumInstance) : (m : Nat) → m ≤ I.k → JoinTree (PortRel I)
  | 0, _ => .join (.leaf (.inl .hub)) (.leaf (.inl .hubSeed))
  | m + 1, hm => .join (portSpine I m (by omega)) (.leaf (.inr ⟨m, hm⟩))

private theorem spine_mem (m : Nat) (hm : m ≤ inst.k) :
    (portSpine inst m hm).leafSet.toLeft = {.hub, .hubSeed} ∧
    ∀ i, Sum.inr i ∈ (portSpine inst m hm).leafSet ↔ i.val < m := by
  induction m with
  | zero =>
    constructor
    · ext; simp [portSpine]
    · simp [portSpine]
  | succ m ih =>
    obtain ⟨hl, hr⟩ := ih (by omega)
    constructor
    · simpa [portSpine] using hl
    · intro i; simp [portSpine, hr, Fin.ext_iff]; omega

private theorem spine_prev (m : Nat) (hm : m ≤ inst.k)
    (i : Fin inst.k) (hi : i.val ≤ m) : prevPort i ∈ (portSpine inst m hm).leafSet := by
  unfold prevPort
  split
  · rw [← Finset.mem_toLeft, (spine_mem m hm).1]; simp
  · exact ((spine_mem m hm).2 _).mpr (by simp; omega)

private theorem spine_card (m : Nat) (hm : m ≤ inst.k) :
    (subcubicProblem inst).card (portSpine inst m hm).leafSet = LScale inst * H inst := by
  have hp : (∏ i ∈ (portSpine inst m hm).leafSet.toRight,
      portFactor (portSpine inst m hm).leafSet i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi' := ((spine_mem m hm).2 i).mp (Finset.mem_toRight.mp hi)
    simp [portFactor, spine_prev m hm i hi'.le]
  have hh : Sum.inl GadgetRel.hub ∈ (portSpine inst m hm).leafSet := by
    rw [← Finset.mem_toLeft, (spine_mem m hm).1]; simp
  have hc : (scaledProblem inst).card {.hub, .hubSeed} = LScale inst * H inst := by
    rw [Finset.pair_comm, budget_scale inst
      (treeSubtreeAt_pair_of_parent inst (v := .hubSeed) (p := .hub) rfl),
      Finset.pair_comm, card_hub_hubSeed]
  rw [split_card, hp, mul_one, (spine_mem m hm).1, ← hc, scaled_as_prod]
  simp [origFactor, portInside, portParent, oldParent, parentIn, parent, hh]

private theorem spine_valid (m : Nat) (hm : m ≤ inst.k) :
    let t := portSpine inst m hm
    t.leaves.Nodup ∧ NoCrossProducts (subcubicProblem inst) t ∧
    COut (subcubicProblem inst) t = ((m : Rat) + 1) * (LScale inst * H inst) ∧
    (cherries t).length = 1 := by
  induction m with
  | zero =>
    refine ⟨by simp [portSpine], ⟨⟨.inl .hub, by simp, .inl .hubSeed, by simp, .inl rfl⟩,
      trivial, trivial⟩, ?_, rfl⟩
    simpa [COut, portSpine] using spine_card (inst := inst) 0 hm
  | succ m ih =>
    let i : Fin inst.k := ⟨m, hm⟩
    let t := portSpine inst m (by omega)
    obtain ⟨hn, hc, hcost, hch⟩ := ih (by omega)
    have hp : prevPort i ∈ t.leafSet := spine_prev m _ i le_rfl
    have hi : Sum.inr i ∉ t.leafSet := by rw [(spine_mem m _).2]; simp [i]
    have hon : On (subcubicProblem inst) (t.leafSet ∪ {Sum.inr i}) (.join t (.leaf (.inr i))) :=
      glueOn ⟨rfl, hn, hc⟩ ⟨rfl, by simp, trivial⟩ (by simpa using hi)
        ⟨prevPort i, hp, .inr i, by simp, .inl rfl⟩
    refine ⟨hon.2.1, hon.2.2, ?_, ?_⟩
    · have hcard := spine_card (inst := inst) (m + 1) hm
      rw [portSpine, leafSet_join] at hcard
      dsimp only [portSpine]
      rw [COut_join, hcard, hcost, COut_leaf]; push_cast; ring
    · change (cherries (.join t (.leaf (.inr i)))).length = 1
      change (cherries t).length = 1 at hch
      generalize t = u at hch ⊢
      cases u with
      | leaf _ => rfl
      | join a b =>
        change ([] ++ (cherries (.join a b) ++ [])).length = 1
        simpa using hch

/-- Replace just the hub cherry, before any selector merge, by the port spine. -/
inductive PortExpansion : JoinTree (GadgetRel inst) → JoinTree (PortRel inst) → Prop
  | leaf (v : GadgetRel inst) (h : v ≠ .hub) : PortExpansion (.leaf v) (.leaf (.inl v))
  | hub : PortExpansion (hubCherry inst) (portSpine inst inst.k le_rfl)
  | join {l r u w} : PortExpansion l u → PortExpansion r w → PortExpansion (.join l r) (.join u w)

private theorem expand_exists {t : JoinTree (GadgetRel inst)} (hn : t.leaves.Nodup)
    (hs : GadgetRel.hub ∈ t.leafSet → Subtree (hubCherry inst) t) :
    ∃ u, PortExpansion t u := by
  induction t with
  | leaf v =>
    refine ⟨_, .leaf v ?_⟩
    rintro rfl; have := hs (by simp); cases this
  | join l r ihl ihr =>
    by_cases he : hubCherry inst = .join l r
    · rw [← he]; exact ⟨_, .hub⟩
    have hd := children_leafSets_disjoint l r hn
    have hm {s : JoinTree (GadgetRel inst)} (h : Subtree (hubCherry inst) s) :
        GadgetRel.hub ∈ s.leafSet := subtree_leafSet_subset inst h (by simp [hubCherry])
    obtain ⟨u, hu⟩ := ihl (List.nodup_append.mp hn).1 (by
      intro h; cases hs (by simp [h]) with
      | refl => exact (he rfl).elim
      | left h => exact h
      | right h' => exact (Finset.disjoint_left.mp hd h (hm h')).elim)
    obtain ⟨w, hw⟩ := ihr (List.nodup_append.mp hn).2.1 (by
      intro h; cases hs (by simp [h]) with
      | refl => exact (he rfl).elim
      | right h => exact h
      | left h' => exact (Finset.disjoint_left.mp hd (hm h') h).elim)
    exact ⟨_, .join hu hw⟩

private theorem expanded_set {t : JoinTree (GadgetRel inst)} {u : JoinTree (PortRel inst)}
    (h : PortExpansion t u) : u.leafSet.toLeft = t.leafSet ∧
      ∀ i, Sum.inr i ∈ u.leafSet ↔ GadgetRel.hub ∈ t.leafSet := by
  induction h with
  | leaf v h =>
    constructor
    · ext; simp
    · simp [Ne.symm h]
  | hub =>
    obtain ⟨hl, hr⟩ := spine_mem (inst := inst) inst.k le_rfl
    simp [hubCherry, hl, hr]
  | join _ _ hl hr => simp [Finset.toLeft_union, hl.1, hr.1, hl.2, hr.2]

private theorem expanded_edge {l r : JoinTree (GadgetRel inst)} {u w : JoinTree (PortRel inst)}
    (hl : PortExpansion l u) (hr : PortExpansion r w)
    {a b : GadgetRel inst} (ha : a ∈ l.leafSet) (hb : b ∈ r.leafSet) (h : parent b = some a) :
    HasCrossingEdge (subcubicProblem inst) u.leafSet w.leafSet := by
  have hb' : Sum.inl b ∈ w.leafSet := by rw [← Finset.mem_toLeft, (expanded_set hr).1]; exact hb
  rcases parent_lift h with hp | ⟨rfl, i, hp⟩
  · exact ⟨.inl a, by rw [← Finset.mem_toLeft, (expanded_set hl).1]; exact ha,
      .inl b, hb', .inl hp⟩
  · exact ⟨.inr i, ((expanded_set hl).2 i).mpr ha, .inl b, hb', .inl hp⟩

private theorem expanded_single {t : JoinTree (GadgetRel inst)} {u : JoinTree (PortRel inst)}
    (h : PortExpansion t u) (ht : t.leaves.Nodup) (hu : u.leaves.Nodup) :
    u.leafSet.card = 1 ↔ t.leafSet.card = 1 := by
  rw [leafSet_card_eq_one_iff_leaf ht, leafSet_card_eq_one_iff_leaf hu]
  cases h with
  | leaf => simp
  | join => simp
  | hub =>
    have hch := (spine_valid (inst := inst) inst.k le_rfl).2.2.2
    simp only [hubCherry, reduceCtorEq, exists_false, iff_false]
    rintro ⟨a, ha⟩; rw [ha] at hch; contradiction

def overhead (I : MCSumInstance) (S : Finset (GadgetRel I)) : Rat :=
  if .hub ∈ S then I.k * (LScale I * H I) else 0

theorem expansion_spec {t : JoinTree (GadgetRel inst)} {u : JoinTree (PortRel inst)}
    (h : PortExpansion t u) (hn : t.leaves.Nodup) (hc : NoCrossProducts (scaledProblem inst) t) :
    u.leaves.Nodup ∧ NoCrossProducts (subcubicProblem inst) u ∧
    COut (subcubicProblem inst) u = COut (scaledProblem inst) t + overhead inst t.leafSet ∧
    (cherries u).length = (cherries t).length := by
  induction h with
  | leaf v h => simp [overhead, Ne.symm h, NoCrossProducts, cherries]
  | hub =>
    obtain ⟨hs, hx, hcost, hch⟩ := spine_valid (inst := inst) inst.k le_rfl
    refine ⟨hs, hx, ?_, hch⟩
    have he : (scaledProblem inst).card {.hub, .hubSeed} = LScale inst * H inst := by
      rw [Finset.pair_comm, budget_scale inst
        (treeSubtreeAt_pair_of_parent inst (v := .hubSeed) (p := .hub) rfl),
        Finset.pair_comm, card_hub_hubSeed]
    simp [hubCherry, hcost, overhead, he]; ring
  | @join l r u w hl hr ihl ihr =>
    have hd := children_leafSets_disjoint l r hn
    obtain ⟨hnl, hnr, _⟩ := List.nodup_append.mp hn
    obtain ⟨hx, hcl, hcr⟩ := hc
    obtain ⟨un, uc, hu, huch⟩ := ihl hnl hcl
    obtain ⟨wn, wc, hw, hwch⟩ := ihr hnr hcr
    have hdis : Disjoint u.leafSet w.leafSet := by
      rw [Finset.disjoint_left]; intro x
      cases x with
      | inl v =>
        rw [← Finset.mem_toLeft, ← Finset.mem_toLeft, (expanded_set hl).1, (expanded_set hr).1]
        exact fun h => Finset.disjoint_left.mp hd h
      | inr i =>
        rw [(expanded_set hl).2, (expanded_set hr).2]
        exact fun h => Finset.disjoint_left.mp hd h
    have hcross : HasCrossingEdge (subcubicProblem inst) u.leafSet w.leafSet := by
      obtain ⟨a, ha, b, hb, hx | hx⟩ := hx
      · exact expanded_edge hl hr ha hb hx
      · obtain ⟨i, hi, j, hj, hij⟩ := expanded_edge hr hl hb ha hx
        exact ⟨j, hj, i, hi, hij.symm⟩
    have hv := glueOn ⟨rfl, un, uc⟩ ⟨rfl, wn, wc⟩ hdis hcross
    refine ⟨hv.2.1, hv.2.2, ?_, ?_⟩
    · have hset := expanded_set (PortExpansion.join hl hr)
      have he := saturated_card (u.join w).leafSet (by
        intro i; rw [hset.2, ← Finset.mem_toLeft, hset.1])
      rw [hset.1, leafSet_join, leafSet_join] at he
      rw [COut_join, COut_join, he, hu, hw, leafSet_join]
      have hno : GadgetRel.hub ∈ l.leafSet → GadgetRel.hub ∉ r.leafSet :=
        fun h => Finset.disjoint_left.mp hd h
      simp only [overhead, Finset.mem_union]
      split_ifs <;> first | tauto | ring
    · simp only [cherryLength_join un wn, cherryLength_join hnl hnr, huch, hwch,
        expanded_single hl hnl un, expanded_single hr hnr wn]

private theorem below_trans {R : Type} {s t u : JoinTree R} (h : Subtree s t) (h' : Subtree t u) :
    Subtree s u := by
  induction h' with
  | refl => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

private theorem suffix_below (i : Fin inst.k) (p : Nat) (t : JoinTree (GadgetRel inst)) :
    Subtree t (appendSelSuffix inst i p t) := by
  rw [appendSelSuffix]
  split
  · exact below_trans (.left (.left (.refl _))) (suffix_below i (p + 1) _)
  · exact .refl _
termination_by (inst.gaps i).length - p

private theorem all_suffix_below (a : Fin inst.k → Nat) (t : JoinTree (GadgetRel inst))
    (m : Nat) (hm : m ≤ inst.k) : Subtree t (appendAllSuffixes inst a t m hm) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    rw [appendAllSuffixes]
    exact below_trans (ih _) (suffix_below _ _ _)

/-- The entire seed merge skeleton is fixed: the hub seed is the left child
of the first merge; merge `i` adds exactly selector `i` with its local prefix.
Gate and suffix operations above this subtree need not be prescribed. -/
def FixedSeedOrder (t : JoinTree (GadgetRel inst)) : Prop :=
  ∃ (a : Fin inst.k → Nat) (ha : ∀ i, a i ≤ (inst.gaps i).length),
    Subtree (hubPrefix inst a ha inst.k le_rfl) t

def FixedPortOrder (u : JoinTree (PortRel inst)) : Prop :=
  ∃ t, FixedSeedOrder t ∧ PortExpansion t u

private theorem gate_below (a : Fin inst.k → Nat) (ha : ∀ i, a i ≤ (inst.gaps i).length) :
    Subtree (.join (hubPrefix inst a ha inst.k le_rfl) (.leaf .gate1)) (witnessPlan inst a ha) :=
  below_trans (.left (.refl _)) (all_suffix_below a _ inst.k le_rfl)

theorem witness_order (a : Fin inst.k → Nat) (ha : ∀ i, a i ≤ (inst.gaps i).length) :
    FixedSeedOrder (witnessPlan inst a ha) :=
  ⟨a, ha, below_trans (.left (.refl _)) (gate_below a ha)⟩

theorem expand_ordered {t : JoinTree (GadgetRel inst)} (ht : IsValidPlan (scaledProblem inst) t)
    (ho : FixedSeedOrder t) :
    ∃ u, IsValidPlan (subcubicProblem inst) u ∧ FixedPortOrder u ∧
      (cherries u).length = (cherries t).length ∧
      COut (subcubicProblem inst) u = COut (scaledProblem inst) t + inst.k * (LScale inst * H inst) := by
  have hs : Subtree (hubCherry inst) t := by
    obtain ⟨a, ha, hsub⟩ := ho
    have hh (m : Nat) (hm : m ≤ inst.k) : Subtree (hubCherry inst) (hubPrefix inst a ha m hm) := by
      induction m with
      | zero => exact .refl _
      | succ m ih => exact .left (ih _)
    exact below_trans (hh _ _) hsub
  obtain ⟨u, hu⟩ := expand_exists ht.1.1 (fun _ => hs)
  obtain ⟨hn, hc, hcost, hch⟩ := expansion_spec hu ht.1.1 ht.2
  obtain ⟨hl, hr⟩ := expanded_set hu
  have hfull : u.leafSet = Finset.univ := by
    ext v; cases v with
    | inl v => rw [← Finset.mem_toLeft, hl, ht.1.2]; simp
    | inr i => rw [hr, ht.1.2]; simp
  exact ⟨u, ⟨⟨hn, hfull⟩, hc⟩, ⟨t, ho, hu⟩, hch, by simpa [overhead, ht.1.2] using hcost⟩

/-! ## Quantitative completeness, including the neutral-port overhead -/

def wellValue (I : MCSumInstance) (a : Fin I.k → Nat) :=
  alpha I * (totalChoiceVal I a : Rat) + totalPrefixProd I a

private theorem local_lower (a : Fin inst.k → Nat) (ha : ∀ i, a i ≤ (inst.gaps i).length)
    (m : Nat) (hm : m ≤ inst.k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin inst.k => i.val < m),
      alpha inst * (inst.choiceVal i (a i) : Rat)) ≤
    COut (unscaledProblem inst) (hubPrefix inst a ha m hm) := by
  induction m with
  | zero => simpa using COut_nonneg_unscaled inst (hubPrefix inst a ha 0 hm)
  | succ m ih =>
    let i : Fin inst.k := ⟨m, hm⟩
    have he : Finset.univ.filter (fun j : Fin inst.k => j.val < m + 1) =
        insert i (Finset.univ.filter (fun j : Fin inst.k => j.val < m)) := by
      ext; simp [i, Fin.ext_iff]; omega
    have hs := (selSubtree_spec inst i (a i) (ha i)).2.2.2.2.2.1
    have hn := unscaledCard_nonneg inst ((hubPrefix inst a ha m (by omega)).leafSet ∪
      (selSubtree inst i (a i) (ha i)).leafSet)
    rw [he, Finset.sum_insert (by simp [i]), hubPrefix, COut_join]
    change _ ≤ _ + _ + COut _ (selSubtree inst i (a i) (ha i))
    rw [hs]; linarith [ih (by omega), xVal_pos inst]

theorem witness_bounds (a : Fin inst.k → Nat) (ha : ∀ i, a i ≤ (inst.gaps i).length) :
    let t := witnessPlan inst a ha
    IsValidPlan (scaledProblem inst) t ∧ FixedSeedOrder t ∧ (cherries t).length = inst.k + 1 ∧
    LScale inst * wellValue inst a ≤ COut (scaledProblem inst) t ∧
    COut (scaledProblem inst) t + inst.k * (LScale inst * H inst) ≤
      LScale inst * (wellValue inst a + eps inst ^ 2 / 50) := by
  obtain ⟨hv, hch, hup⟩ := witnessPlan_spec inst a ha
  have hn : ∀ t, NoCrossProducts (unscaledProblem inst) t → NoCrossProducts (scaledProblem inst) t := by
    intro t; induction t with
    | leaf => exact id
    | join l r ihl ihr => exact fun h => ⟨h.1, ihl h.2.1, ihr h.2.2⟩
  refine ⟨⟨hv.1, hn _ hv.2⟩, witness_order a ha, hch, ?_, ?_⟩ <;>
    rw [scaledProblem_COut_eq inst _ hv.1.1 hv.2]
  · apply mul_le_mul_of_nonneg_left _ (LScale_pos inst).le
    apply le_trans _ (COut_subtree_le inst (gate_below a ha))
    obtain ⟨hs, _, _, ht, hcard, _⟩ := hubPrefix_spec inst a ha inst.k le_rfl
    have hl := local_lower a ha inst.k le_rfl
    have he : Finset.univ.filter (fun i : Fin inst.k => i.val < inst.k) = Finset.univ := by ext; simp
    rw [he] at hcard hl
    have hg := card_insert_child inst ht (v := .gate1) (p := .hub)
      (by rw [hs]; simp [hubPrefixSet, inHubPrefix]) rfl ht.1
    rw [COut_join, leafSet_leaf, Finset.union_singleton, hg.2, qMult_gate1, hcard, COut_leaf]
    rw [mul_comm _ (Q inst), ← mul_assoc, ← mul_assoc, Q_mul_H_mul_r_pow, one_mul]
    unfold wellValue totalPrefixProd totalChoiceVal
    rw [Nat.cast_sum, Finset.mul_sum]
    linarith
  · have hh : (inst.k : Rat) * H inst ≤ eps inst ^ 2 / 1000 := by
      have hk : (inst.k : Rat) ≤ inst.numVerts := by
        exact_mod_cast (show inst.k ≤ inst.numVerts by unfold MCSumInstance.numVerts; omega)
      have h := mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_right zero_le_one)) (H_pos inst).le
      apply h.trans; rw [H_eq]; field_simp; exact le_rfl
    rw [← mul_assoc, mul_comm (inst.k : Rat), mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (LScale_pos inst).le
    unfold wellValue; linarith [sq_nonneg (eps inst)]

private theorem well_yes {a : Fin inst.k → Nat} (h : totalChoiceVal inst a = inst.target) :
    wellValue inst a + eps inst ^ 2 / 50 < capU inst := by
  have hu := (totalPrefixProd_well_bounds inst a).2
  unfold wellValue capU; rw [h] at hu ⊢
  nlinarith [sq_pos_of_pos (eps_pos inst)]

private theorem well_small (a : Fin inst.k → Nat) :
    wellValue inst a + eps inst ^ 2 / 50 < 2 := by
  have hp : totalPrefixProd inst a ≤ 1 := Finset.prod_le_one₀
    (fun i _ => by linarith [(prefixProd_bounds inst i (a i)).1])
    (fun i _ => (prefixProd_bounds inst i (a i)).2)
  have h := mul_le_mul (alpha_bounds inst).2 (totalChoiceVal_le_W inst a)
    (Nat.cast_nonneg _) (eps_pos inst).le
  unfold wellValue; nlinarith [eps_mul_W_le inst, eps_pos inst, eps_le_one_div_1000 inst]

/-- Empty prefixes for all positive targets. The zero-target boundary uses
all prefixes instead; their sum is `W > 0`, again strictly above the well. -/
def incumbentChoice (I : MCSumInstance) (i : Fin I.k) : Nat :=
  if I.target = 0 then (I.gaps i).length else 0

private theorem incumbent_diff (I : MCSumInstance) : totalChoiceVal I (incumbentChoice I) ≠ I.target := by
  by_cases h : I.target = 0
  · have hw : I.W ≠ 0 := Nat.ne_of_gt I.hW
    simpa [totalChoiceVal, MCSumInstance.choiceVal, incumbentChoice, h, MCSumInstance.W] using hw
  · simp [totalChoiceVal, MCSumInstance.choiceVal, incumbentChoice, h, Ne.symm h]

end Ports

/-! ## The decision, fixed-order, and incumbent reductions -/

/-- The matching budget is exact at both thresholds. In particular its bound on
output cherries holds for *all* improving plans, not just for the witnesses. -/
structure RobustReduction {R : Type} [Fintype R] [DecidableEq R] (P : Prop)
    (I : MCSumInstance) (p : Problem R) [DecidableRel p.Adj] (f : GadgetRel I ↪ R)
    (order : JoinTree R → Prop) : Prop where
  decision : P ↔ ∃ t, IsValidPlan p t ∧ COut p t < scaledCapU I
  bounded : P ↔ ∃ t, IsValidPlan p t ∧ (cherries t).length ≤ I.k + 1 ∧ COut p t < scaledCapU I
  fixed : P ↔ ∃ t, IsValidPlan p t ∧ order t ∧ COut p t < scaledCapU I
  fixed_exact : P ↔ ∃ t, IsValidPlan p t ∧ order t ∧ (cherries t).length = I.k + 1 ∧
    COut p t < scaledCapU I
  budget : ExactBudget p (scaledCapU I) I f
  incumbent : ∃ t, IsValidPlan p t ∧ order t ∧ (cherries t).length = I.k + 1 ∧
    scaledCapU I < COut p t ∧ COut p t < 2 * LScale I ∧ ExactBudget p (COut p t) I f
  optimization : ∀ z, IsOptimumValue p z → (P ↔ z < scaledCapU I)

section Robust

variable {R : Type} [Fintype R] [DecidableEq R] {I : MCSumInstance}
  {p : Problem R} [DecidableRel p.Adj] {f : GadgetRel I ↪ R} {order : JoinTree R → Prop}

private theorem robust_of_witnesses {P : Prop} (hp : P ↔ I.HasSolution)
    (sound : ∀ t, IsValidPlan p t → COut p t < scaledCapU I → I.HasSolution)
    (budget : ∀ U, scaledCapU I ≤ U → U ≤ 2 * LScale I → ExactBudget p U I f)
    (witness : ∀ a : Fin I.k → Nat, (∀ i, a i ≤ (I.gaps i).length) →
      ∃ t, IsValidPlan p t ∧ order t ∧ (cherries t).length = I.k + 1 ∧
        LScale I * wellValue I a ≤ COut p t ∧
        COut p t ≤ LScale I * (wellValue I a + eps I ^ 2 / 50)) :
    RobustReduction P I p f order := by
  have comp : P → ∃ t, IsValidPlan p t ∧ order t ∧ (cherries t).length = I.k + 1 ∧
      COut p t < scaledCapU I := by
    intro h
    obtain ⟨a, ha, hs⟩ := hp.mp h
    obtain ⟨t, hv, ho, hch, _, hu⟩ := witness a ha
    exact ⟨t, hv, ho, hch, hu.trans_lt (mul_lt_mul_of_pos_left (well_yes (inst := I) (a := a) hs)
      (LScale_pos I))⟩
  have hd : P ↔ ∃ t, IsValidPlan p t ∧ COut p t < scaledCapU I := by
    constructor
    · intro h; obtain ⟨t, hv, _, _, hc⟩ := comp h; exact ⟨t, hv, hc⟩
    · rintro ⟨t, hv, hc⟩; exact hp.mpr (sound t hv hc)
  have hhi : scaledCapU I ≤ 2 * LScale I := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (capU_lt_two I).le (LScale_pos I).le
  refine ⟨hd, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨comp, ?_⟩, budget _ le_rfl hhi, ?_, ?_⟩
  · intro h; obtain ⟨t, hv, _, hch, hc⟩ := comp h; exact ⟨t, hv, hch.le, hc⟩
  · rintro ⟨t, hv, _, hc⟩; exact hd.mpr ⟨t, hv, hc⟩
  · intro h; obtain ⟨t, hv, ho, _, hc⟩ := comp h; exact ⟨t, hv, ho, hc⟩
  · rintro ⟨t, hv, _, hc⟩; exact hd.mpr ⟨t, hv, hc⟩
  · rintro ⟨t, hv, _, _, hc⟩; exact hd.mpr ⟨t, hv, hc⟩
  · obtain ⟨t, hv, ho, hch, hl, hu⟩ := witness (incumbentChoice I)
      (by intro i; unfold incumbentChoice; split <;> omega)
    have lo : scaledCapU I < COut p t :=
      (mul_lt_mul_of_pos_left (no_well_gt_capU I (incumbent_diff I)) (LScale_pos I)).trans_le hl
    have hi : COut p t < 2 * LScale I := by
      rw [mul_comm]; exact hu.trans_lt (mul_lt_mul_of_pos_left (well_small (incumbentChoice I))
        (LScale_pos I))
    exact ⟨t, hv, ho, hch, lo, hi, budget _ lo.le hi.le⟩
  · rintro z ⟨⟨t, hv, rfl⟩, hz⟩
    constructor
    · intro h; obtain ⟨u, hu, hc⟩ := hd.mp h; exact (hz u hu).trans_lt hc
    · intro h; exact hd.mpr ⟨t, hv, h⟩

theorem scaled_reduction (I : MCSumInstance) {P : Prop} (hp : P ↔ I.HasSolution) :
    RobustReduction P I (scaledProblem I) (Function.Embedding.refl _) FixedSeedOrder := by
  refine robust_of_witnesses hp (fun t hv hc => (theorem_3_1_reduction I).2.2.2.2.1.mpr
    ⟨t, hv, hc⟩) (scaledBudget I) ?_
  intro a ha
  obtain ⟨hv, ho, hch, hl, hu⟩ := witness_bounds a ha
  refine ⟨_, hv, ho, hch, hl, le_trans (le_add_of_nonneg_right ?_) hu⟩
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (LScale_pos I).le (H_pos I).le)

theorem subcubic_reduction (I : MCSumInstance) {P : Prop} (hp : P ↔ I.HasSolution) :
    RobustReduction P I (subcubicProblem I) Function.Embedding.inl FixedPortOrder := by
  refine robust_of_witnesses hp (fun _ hv hc => port_sound hv hc) (portBudget I) ?_
  intro a ha
  obtain ⟨hv, ho, hch, hl, hu⟩ := witness_bounds a ha
  obtain ⟨u, hv', ho', he, hc⟩ := expand_ordered hv ho
  refine ⟨u, hv', ho', he.trans hch, ?_, hc.trans_le hu⟩
  rw [hc]; exact hl.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (LScale_pos I).le (H_pos I).le)))

end Robust

/-! ## Output representation and polynomial bit budgets -/

/-- Every valid plan has at most `n` charge terms, each with at most `2n`
factors. The bound includes addition and reduction to lowest terms. -/
def planBitBudget (n d : Nat) := (2 * (d * n + 1) + 3) * n

/-- A rooted representation of a floor-free binary-encoded tree query.
The parent index specifies exactly the factors used, even off connected supports. -/
structure BinaryTreeQuery {R : Type} [Fintype R] [DecidableEq R] (p : Problem R)
    (par : R → Option R) (base : R → Nat) (sel : R → Rat) (U : Rat) (n d : Nat) : Prop where
  tree : (queryGraph p).IsTree
  vertices : Fintype.card R ≤ n
  edges : ∀ x y, p.Adj x y ↔ par y = some x
  positive : ∀ v, 1 ≤ base v
  selectivities : ∀ v, 0 < sel v ∧ sel v ≤ 1
  factorized : ∀ S, p.card S = (∏ v ∈ S, (base v : Rat)) *
    ∏ v ∈ S.filter (fun v => (par v).any fun x => decide (x ∈ S)), sel v
  parameters : ∀ v, bitLen (base v) ≤ d ∧ RatBits (sel v) d
  threshold : RatBits U d

private theorem finite_prod_bits {R : Type} [Fintype R] [DecidableEq R] {n d : Nat}
    (f : R → Rat) (S : Finset R) (hn : Fintype.card R ≤ n) (h : ∀ v, RatBits (f v) d) :
    RatBits (∏ v ∈ S, f v) (d * n + 1) := by
  have hl := RatBits.prod (S.toList.map f) (b := d) (by
    intro q hq; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq; exact h v)
  rw [← List.prod_toFinset f S.nodup_toList, Finset.toList_toFinset, List.length_map,
    Finset.length_toList] at hl
  exact hl.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (S.card_le_univ.trans hn)) _)

theorem BinaryTreeQuery.plan_bits {R : Type} [Fintype R] [DecidableEq R] {p : Problem R}
    {par : R → Option R} {base : R → Nat} {sel : R → Rat} {U : Rat} {n d : Nat}
    (h : BinaryTreeQuery p par base sel U n d) {t : JoinTree R} (ht : IsValidPlan p t) :
    RatBits (COut p t) (planBitBudget n d) := by
  have hc (S : Finset R) : RatBits (p.card S) (2 * (d * n + 1)) := by
    rw [h.factorized, two_mul]
    exact (finite_prod_bits _ _ h.vertices (fun v => RatBits.natCast (h.parameters v).1)).mul
      (finite_prod_bits _ _ h.vertices fun v => (h.parameters v).2)
  let a := 2 * (d * n + 1) + 3
  have haux (u : JoinTree R) : RatBits (COut p u) (a * u.leaves.length - (a - 1)) := by
    induction u with
    | leaf v =>
      rw [COut_leaf, leaves_leaf, List.length_singleton, mul_one]
      exact (show RatBits 0 1 by unfold RatBits bitLen; decide).mono (by unfold a; omega)
    | join l r ihl ihr =>
      have hp (s : JoinTree R) : 1 ≤ s.leaves.length :=
        (Finset.card_pos.mpr (leafSet_nonempty s)).trans_le (List.toFinset_card_le _)
      have hs (s : JoinTree R) : a ≤ a * s.leaves.length := Nat.le_mul_of_pos_right _ (hp s)
      rw [COut_join, leaves_join, List.length_append, Nat.mul_add]
      apply (((hc _).add ihl).add ihr).mono
      have hsl := hs l; have hsr := hs r; unfold a at *; omega
  apply (haux t).mono
  have hlen : t.leaves.length ≤ n := by
    rw [← List.toFinset_card_of_nodup ht.1.1]
    exact (Finset.card_le_univ _).trans h.vertices
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left a hlen)

def portBitBudget (n b : Nat) := bitBudget n b + (bitBudget n b * n + 1)

theorem portBits (I : MCSumInstance) (n b : Nat) (hn : I.numVerts ≤ n)
    (hb : 1 ≤ b) (hw : I.W < 2 ^ b) :
    (∀ v : PortRel I, bitLen (portBaseNat v) ≤ portBitBudget n b ∧
      RatBits (portSel v) (portBitBudget n b)) ∧ RatBits (scaledCapU I) (portBitBudget n b) := by
  obtain ⟨hs, hcap⟩ := scaledBits I n b hn hb hw
  have hle : bitBudget n b ≤ portBitBudget n b := Nat.le_add_right _ _
  have hd : bitLen (∏ v, (scaledSel I v).den) ≤ bitBudget n b * n + 1 := by
    have hh := finite_prod_bits (fun v => ((scaledSel I v).den : Rat)) Finset.univ
      ((card_gadgetRel I).le.trans hn) (fun v => RatBits.natCast (hs v).2.2)
    rw [← Nat.cast_prod] at hh
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using hh.1
  have hg : bitLen (portBase I) ≤ portBitBudget n b := bitLen_mul (hs .hub).1 hd
  refine ⟨?_, hcap.mono hle⟩
  intro v; cases v with
  | inl v => exact ⟨(hs v).1.trans hle, (hs v).2.mono hle⟩
  | inr i => exact ⟨hg, by rw [portSel, one_div]; exact (RatBits.natCast hg).inv⟩

theorem scaled_binary (I : MCSumInstance) (n b : Nat) (hn : I.numVerts ≤ n)
    (hb : 1 ≤ b) (hw : I.W < 2 ^ b) :
    BinaryTreeQuery (scaledProblem I) parent (scaledBaseNat I) (scaledSel I)
      (scaledCapU I) n (bitBudget n b) := by
  obtain ⟨hs, hcap⟩ := scaledBits I n b hn hb hw
  refine ⟨scaledProblem_isTree I, (card_gadgetRel I).le.trans hn, fun _ _ => Iff.rfl,
    scaledBaseNat_ge_one I, scaledSel_mem_Ioc I, ?_, hs, hcap⟩
  intro S
  have he (v : GadgetRel I) : parentIn S v = (parent v).any (fun x => decide (x ∈ S)) := by
    unfold parentIn; cases parent v <;> rfl
  change factorizedCard (scaledBase I) (scaledSel I) S = _
  simp only [factorizedCard, he, scaledBase]

theorem subcubic_binary (I : MCSumInstance) (n b : Nat) (hn : I.numVerts ≤ n)
    (hb : 1 ≤ b) (hw : I.W < 2 ^ b) :
    BinaryTreeQuery (subcubicProblem I) portParent portBaseNat portSel
      (scaledCapU I) (2 * n) (portBitBudget n b) := by
  obtain ⟨hs, hcap⟩ := portBits I n b hn hb hw
  refine ⟨port_tree I _, ?_, fun _ _ => Iff.rfl, portBaseNat_ge, portSel_bounds, ?_, hs, hcap⟩
  · unfold PortRel; rw [Fintype.card_sum, card_gadgetRel, Fintype.card_fin]
    unfold MCSumInstance.numVerts at *; omega
  · intro S
    have he (v : PortRel I) : portInside S v = (portParent v).any (fun x => decide (x ∈ S)) := by
      unfold portInside; cases portParent v <;> rfl
    simp only [subcubicProblem, he]

/-- The total span has polynomial bit length even when the input bound
is stated only for the individual binary-encoded gaps. -/
theorem span_bits (I : MCSumInstance) {n b : Nat} (hn : I.numVerts ≤ n)
    (hg : ∀ i, ∀ x ∈ I.gaps i, bitLen x ≤ b) : I.W < 2 ^ (n + b) := by
  have hs (i : Fin I.k) : (I.gaps i).sum ≤ (I.gaps i).length * 2^b := by
    rw [← smul_eq_mul]
    apply List.sum_le_length_nsmul
    intro x hx
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (hg i x hx))
  have hw := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← Finset.sum_mul] at hw
  unfold MCSumInstance.numVerts at hn
  rw [pow_add]
  exact hw.trans_lt (Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := n))) (by positivity))

instance portGraphDecidable (I : MCSumInstance) : DecidableRel (queryGraph (subcubicProblem I)).Adj :=
  portDecidableAdj _

/-- Normalized MC-SUM version of Theorem 3.1. Only input-size hypotheses
are needed, including for the zero-target boundary. -/
theorem theorem_3_1_mc (I : MCSumInstance) {n b : Nat} (hn : I.numVerts ≤ n)
    (hg : ∀ i, ∀ x ∈ I.gaps i, bitLen x ≤ b) :
    BinaryTreeQuery (scaledProblem I) parent (scaledBaseNat I) (scaledSel I)
      (scaledCapU I) n (bitBudget n (n + b)) ∧
    RobustReduction I.HasSolution I (scaledProblem I) (Function.Embedding.refl _) FixedSeedOrder := by
  have hp : 1 ≤ n + b := by unfold MCSumInstance.numVerts at hn; omega
  exact ⟨scaled_binary I _ _ hn hp (span_bits I hn hg), scaled_reduction I Iff.rfl⟩

/-- Normalized MC-SUM version of Corollary 3.1. -/
theorem corollary_3_1_mc (I : MCSumInstance) {n b : Nat} (hn : I.numVerts ≤ n)
    (hg : ∀ i, ∀ x ∈ I.gaps i, bitLen x ≤ b) :
    BinaryTreeQuery (subcubicProblem I) portParent portBaseNat portSel
      (scaledCapU I) (2 * n) (portBitBudget n (n + b)) ∧
    (∀ v, (queryGraph (subcubicProblem I)).degree v ≤ 3) ∧
    RobustReduction I.HasSolution I (subcubicProblem I) Function.Embedding.inl FixedPortOrder := by
  have hp : 1 ≤ n + b := by unfold MCSumInstance.numVerts at hn; omega
  exact ⟨subcubic_binary I _ _ hn hp (span_bits I hn hg), port_degree I _, subcubic_reduction I Iff.rfl⟩

/-! ## Composition with Multicolored Clique -/

def toMCSum (mc : MulticoloredCliqueInstance) :=
  normalizeMC (listCount_pos mc) (rawLists mc) (rawTarget mc)

theorem clique_iff_sum (mc : MulticoloredCliqueInstance) : mc.HasClique ↔ (toMCSum mc).HasSolution :=
  (clique_raw_iff mc).trans (normalizeMC_iff _ _ _)

def digitBudget (mc : MulticoloredCliqueInstance) := mc.c ^ 2 * (Nat.log2 mc.m + 3)

def spanBudget (mc : MulticoloredCliqueInstance) := mc.c ^ 2 + digitBudget mc

def vertexBudget (mc : MulticoloredCliqueInstance) := 2 * (mc.c ^ 2 + 1) + 2 + 2 * (mc.c ^ 2 * mc.m ^ 2)

private theorem digits_pos (mc : MulticoloredCliqueInstance) : 2 ≤ digitBudget mc := by
  have hc : 1 ≤ mc.c ^ 2 := (listCount_pos mc).trans (listCount_le mc)
  unfold digitBudget; exact (show 2 ≤ mc.m.log2 + 3 by omega).trans (Nat.le_mul_of_pos_left _ hc)

/-- The raw lists and target are bounded in `rawBits` and `rawSize`; here
the same bound applies after normalization to each gap and each prefix. -/
structure EncodingBounds (mc : MulticoloredCliqueInstance) (I : MCSumInstance) : Prop where
  count : I.k = mc.c + mc.c * (mc.c - 1) / 2
  quadratic : I.k ≤ mc.c ^ 2
  positive : 1 ≤ I.target
  target : bitLen I.target ≤ digitBudget mc
  lists : ∀ i, (I.gaps i).length ≤ mc.m ^ 2
  gaps : ∀ i, ∀ x ∈ I.gaps i, bitLen x ≤ digitBudget mc
  values : ∀ i p, bitLen (I.choiceVal i p) ≤ digitBudget mc
  span : I.W < 2 ^ spanBudget mc
  vertices : I.numVerts ≤ vertexBudget mc

theorem toMCSum_bounds (mc : MulticoloredCliqueInstance) : EncodingBounds mc (toMCSum mc) := by
  let I := toMCSum mc
  have hk : I.k = listCount mc := normalizeMC_k _ _ _
  have hc := hk.le.trans (listCount_le mc)
  have hm : 1 ≤ mc.m ^ 2 := mc.hm.trans (by rw [sq]; exact Nat.le_mul_self _)
  obtain ⟨ht, hl⟩ := normalizeMC_bounds (listCount_pos mc) (rawLists mc) (rawTarget mc)
    hm (digits_pos mc) (rawSize mc) (rawBits mc).1 (rawBits mc).2
  change ∀ i, (I.gaps i).length ≤ mc.m ^ 2 ∧ (I.gaps i).sum < 2 ^ digitBudget mc at hl
  have hb : 1 ≤ digitBudget mc := le_trans (by decide) (digits_pos mc)
  refine ⟨hk, hc, normalizeMC_pos _ _ _, bitLen_of_lt hb ht, fun i => (hl i).1, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    apply bitLen_of_lt hb
    exact lt_of_le_of_lt ((List.singleton_sublist.mpr hx).sum_le_sum (fun _ _ => Nat.zero_le _) |>
      fun h => by simpa [I] using h) (hl i).2
  · intro i p
    exact bitLen_of_lt hb (lt_of_le_of_lt ((List.take_sublist p _).sum_le_sum
      (fun _ _ => Nat.zero_le _)) (hl i).2)
  · have hs : I.W ≤ I.k * 2 ^ digitBudget mc := by
      simpa [MCSumInstance.W] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hl i).2.le))
    rw [spanBudget, pow_add]
    exact hs.trans_lt (Nat.mul_lt_mul_of_pos_right (hc.trans_lt Nat.lt_two_pow_self) (by positivity))
  · have hs : (∑ i, (I.gaps i).length) ≤ I.k * mc.m ^ 2 := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hl i).1))
    have he := hs.trans (Nat.mul_le_mul_right _ hc)
    change I.numVerts ≤ vertexBudget mc
    unfold MCSumInstance.numVerts vertexBudget; omega

private theorem span_pos (mc : MulticoloredCliqueInstance) : 1 ≤ spanBudget mc := by
  unfold spanBudget; have := digits_pos mc; omega

/-- End-to-end tree reduction. The decision predicate is the original clique
predicate, without a promise about nonempty edge lists or a nontrivial target. -/
theorem theorem_3_1_complete (mc : MulticoloredCliqueInstance) :
    let I := toMCSum mc
    EncodingBounds mc I ∧ (mc.HasClique ↔ I.HasSolution) ∧
    BinaryTreeQuery (scaledProblem I) parent (scaledBaseNat I) (scaledSel I)
      (scaledCapU I) (vertexBudget mc) (bitBudget (vertexBudget mc) (spanBudget mc)) ∧
    RobustReduction mc.HasClique I (scaledProblem I) (Function.Embedding.refl _) FixedSeedOrder := by
  have h := toMCSum_bounds mc
  exact ⟨h, clique_iff_sum mc, scaled_binary _ _ _ h.vertices (span_pos mc) h.span,
    scaled_reduction _ (clique_iff_sum mc)⟩

/-- End-to-end reduction to maximum degree three with the same cap, exact
affordable matching size, and fixed sequence of selector merges. -/
theorem corollary_3_1_complete (mc : MulticoloredCliqueInstance) :
    let I := toMCSum mc
    EncodingBounds mc I ∧ (mc.HasClique ↔ I.HasSolution) ∧
    BinaryTreeQuery (subcubicProblem I) portParent portBaseNat portSel
      (scaledCapU I) (2 * vertexBudget mc) (portBitBudget (vertexBudget mc) (spanBudget mc)) ∧
    (∀ v, (queryGraph (subcubicProblem I)).degree v ≤ 3) ∧
    RobustReduction mc.HasClique I (subcubicProblem I) Function.Embedding.inl FixedPortOrder := by
  have h := toMCSum_bounds mc
  exact ⟨h, clique_iff_sum mc, subcubic_binary _ _ _ h.vertices (span_pos mc) h.span,
    port_degree _ _, subcubic_reduction _ (clique_iff_sum mc)⟩

end

end JoinOrder.HardnessComplete

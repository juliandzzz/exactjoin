import JoinOrderNext.BottleneckIntervals
import JoinOrderNext.BottleneckSchedule

/-! A schedule step expands into one private attachment or a walk of public
singletons. The realized charge is the schedule balance times `R`, less the
initial buffer. Every new hub join retains the protected margin when `8 ∣ R`. -/

namespace JoinOrder.Bottleneck.Unary

open Finset

variable {m r R : ℕ} {I : X3C m r} {S : Finset (Fin m)}
  {T : Finset (Fin m × Fin 6)} {g : Bool}

private theorem downward (h : I.Run S T g) : ∀ e ∈ T, ∀ j < e.2, (e.1,j) ∈ T := by
  induction h with
  | start => simp
  | launch _ _ _ _ _ ih | gate _ _ ih => exact ih
  | pay _ e _ _ prior _ ih =>
    intro f hf j hj
    apply mem_insert_of_mem
    rcases mem_insert.mp hf with rfl | hf
    · exact prior j hj
    · exact ih f hf j hj
  | privateArm _ a _ _ _ ih =>
    intro e he j hj
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (ih e he j hj)
    · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp he).1, mem_univ _⟩)

/-- Number of vertices consumed on each arm after a schedule prefix. -/
private def stage (I : X3C m r) (R : ℕ) (S : Finset (Fin m)) (T : Finset (Fin m × Fin 6))
    (g : Bool) : Arm m → ℕ
  | .inl a =>
    if a ∈ S then (bank m r R).length +
      ∑ j, if (a,j) ∈ T then (bill I R a j).length else 0
    else 0
  | .inr false => if g then (gate m r R).length else 0
  | .inr true => (buffer R).length

private theorem at_start (h : I.Run S T g) (e : Fin m × Fin 6) (fresh : e ∉ T)
    (active : e.1 ∈ S) (prior : ∀ j < e.2, (e.1,j) ∈ T) :
    stage I R S T g (.inl e.1) = start I R e := by
  simp only [stage, active, ite_true, start, offset]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  have hiff : (e.1,j) ∈ T ↔ j < e.2 := by
    refine ⟨fun hj => ?_, prior j⟩
    rcases lt_trichotomy j e.2 with hlt | rfl | hgt
    · exact hlt
    · exact (fresh hj).elim
    · exact (fresh (downward h _ hj e.2 hgt)).elim
  simp [hiff]

private theorem after_pay (h : I.Run S T g) (e : Fin m × Fin 6) (fresh : e ∉ T)
    (active : e.1 ∈ S) (prior : ∀ j < e.2, (e.1,j) ∈ T) :
    stage I R S (insert e T) g (.inl e.1) = start I R e + (bill I R e.1 e.2).length := by
  rw [← at_start h e fresh active prior]
  rcases e with ⟨a,i⟩
  simp only [stage, active, ite_true, ← sum_filter]
  have hset : univ.filter (fun j => (a,j) ∈ insert (a,i) T) =
      insert i (univ.filter fun j => (a,j) ∈ T) := by
    ext j
    simp
  rw [hset, sum_insert (by simpa using fresh)]
  omega

private theorem stage_same {S' : Finset (Fin m)} {T' : Finset (Fin m × Fin 6)} (a : Fin m)
    (hs : ∀ b, b ≠ a → (b ∈ S' ↔ b ∈ S))
    (ht : ∀ b, b ≠ a → ∀ j, (b,j) ∈ T' ↔ (b,j) ∈ T) :
    ∀ c, c ≠ .inl a → stage I R S' T' g c = stage I R S T g c := by
  rintro (b|_|_) hne
  · have hb : b ≠ a := fun eq => hne (congrArg Sum.inl eq)
    simp only [stage, hs b hb, ht b hb]
  · rfl
  · rfl

private def scaled (R : ℕ) (n : ℤ) := n * R - ↑(R/4 : ℕ)

private theorem scaled_add (R : ℕ) (n d : ℤ) : scaled R (n+d) = scaled R n + d*R := by
  unfold scaled
  rw [add_mul]
  omega

/-- Allow the private-arm barrier to spend at most half the buffer. -/
private def Safe (R : ℕ) (b : ℤ) : Prop := b ≤ 0 ∧ (8 ∣ R → 8*b ≤ -(R : ℤ))

private theorem safe_of_le {b : ℤ} (h : b ≤ -↑(R/4 : ℕ) + ↑(R/8 : ℕ)) : Safe R b := by
  constructor
  · omega
  · intro hd
    omega

private theorem scaled_safe {n : ℤ} (h : n ≤ 0) : Safe R (scaled R n) := by
  have := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg R)
  apply safe_of_le
  unfold scaled
  omega

private theorem scaled_cap {n b : ℤ} {d : ℕ} (h : n + d ≤ 0) (hb : b ≤ ↑(d*R)) :
    Safe R (scaled R n + b) := by
  have hscale := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg R)
  rw [add_mul] at hscale
  rw [Nat.cast_mul] at hb
  apply safe_of_le
  unfold scaled
  omega

private def Realized (I : X3C m r) (R : ℕ) (S : Finset (Fin m)) (T : Finset (Fin m × Fin 6))
    (g : Bool) : Prop := Plan I R (stage I R S T g) (scaled R (X3C.balance S T g))

private theorem safe_walk {a : Arm m} {i k : ℕ} {K K' : Arm m → ℕ} {b b' : ℤ}
    (h : Plan I R K b) (src : K a = i) (dst : K' a = k) (same : ∀ c, c ≠ a → K' c = K c)
    (val : b' = b + (charge (word I R a) k - charge (word I R a) i))
    (le : i ≤ k) (hk : k ≤ (word I R a).length)
    (cap : ∀ t, i < t → t ≤ k → Safe R (b + (charge (word I R a) t - charge (word I R a) i))) :
    Plan I R K' b' :=
  h.walk src dst same val le hk (fun t ht hk => (cap t ht hk).1)
    (fun hd t ht hk => (cap t ht hk).2 hd)

private theorem begin_plan (I : X3C m r) (R : ℕ) : Realized I R ∅ ∅ false := by
  have hstage : stage I R ∅ ∅ false =
      fun a => if a = .inr true then (buffer R).length else 0 := by
    funext a
    rcases a with a|_|_ <;> simp [stage]
  have hnet : scaled R (X3C.balance (∅ : Finset (Fin m)) ∅ false) = (buffer R).sum := by
    simp [scaled, X3C.balance]
  unfold Realized
  rw [hstage, hnet]
  exact Plan.buffer I R

private theorem launch (hR : 0 < R) (h : Realized I R S T g) (a : Fin m) (fresh : a ∉ S)
    (prior : ∀ f ∈ T, f.1 ∈ S) (cap : X3C.balance S T g - 1 ≤ 0) :
    Realized I R (insert a S) T g := by
  have hnet : X3C.balance (insert a S) T g = X3C.balance S T g + -1 := by
    simp only [X3C.balance, card_insert_of_notMem fresh]
    omega
  have safe : Safe R (scaled R (X3C.balance (insert a S) T g)) := scaled_safe (by omega)
  refine Plan.attach h (a := .inl a) (by simp [stage, fresh]) ?_ ?_ ?_
    (cover_segment I hR a) safe.1 safe.2
  · have hempty (j : Fin 6) : (a,j) ∉ T := fun hj => fresh (prior _ hj)
    simp [stage, hempty]
  · exact stage_same a (fun b hb => by simp [hb]) (fun _ _ _ => Iff.rfl)
  · rw [word, charge_zero, triple, charge_append, charge_full _ le_rfl, sum_bank,
      Nat.sub_self, charge_zero, hnet, scaled_add]
    simp

private theorem open_gate (h : Realized I R S T false) (cap : X3C.balance S T false + r ≤ 0) :
    Realized I R S T true := by
  refine safe_walk h (a := .inr false) (i := 0) (k := (gate m r R).length) rfl rfl ?_ ?_
    (Nat.zero_le _) le_rfl ?_
  · rintro (a|_|_) hne <;> first | rfl | exact (hne rfl).elim
  · rw [word, charge_full _ le_rfl, sum_gate, charge_zero]
    simp [scaled, X3C.balance, sub_mul]
    omega
  · intro t _ _
    rw [word, charge_zero, sub_zero, gate]
    exact scaled_cap cap (run_max (r*R) ((r+5*m)*R) t)

private theorem pay (prev : I.Run S T g) (h : Realized I R S T g) (e : Fin m × Fin 6)
    (fresh : e ∉ T) (active : e.1 ∈ S) (prior : ∀ j < e.2, (e.1,j) ∈ T)
    (cap : X3C.balance S T g + ↑(5*(m-r)+I.label e : ℕ) + 1 ≤ 0) :
    Realized I R S (insert e T) g := by
  refine safe_walk h (at_start prev e fresh active prior) (after_pay prev e fresh active prior)
    ?_ ?_ (Nat.le_add_right _ _) ?_ ?_
  · refine stage_same e.1 (fun _ _ => Iff.rfl) ?_
    intro b hb j
    have hne : (b,j) ≠ e := fun he => hb (congrArg Prod.fst he)
    simp [hne]
  · have hnet : X3C.balance S (insert e T) g = X3C.balance S T g + 1 := by
      simp only [X3C.balance, card_insert_of_notMem fresh]
      omega
    rw [word, charge_payment I R e _ le_rfl, charge_full _ le_rfl, bill, sum_payment,
      hnet, scaled_add, one_mul]
  · rw [word, triple, List.length_append, start, Nat.add_assoc]
    exact Nat.add_le_add_left (offset_end _ _) _
  · intro t ht hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    rw [word, charge_payment I R e k (by omega), bill, Prod.mk.eta, payment]
    refine scaled_cap (d := D m r + I.label e + 1) ?_ (run_max _ _ _)
    unfold D
    omega

/-- Spend part of the buffer to walk the short barrier prefix, then attach
the preassembled remainder. The latter restores the full buffer. -/
private theorem private_arm (hR : 0 < R) (h : Realized I R S T g) (a : Fin m)
    (fresh : a ∉ S) (prior : ∀ f ∈ T, f.1 ∈ S) (cap : X3C.balance S T g + 5 ≤ 0) :
    Realized I R (insert a S) (T ∪ ({a} ×ˢ univ)) g := by
  let d := 5*R + R/8
  let K := Function.update (stage I R S T g) (.inl a) d
  have hd : d ≤ H m r R := by
    have := room m r hR
    unfold d
    omega
  have prefixPlan : Plan I R K (scaled R (X3C.balance S T g) + d) := by
    refine safe_walk h (a := .inl a) (i := 0) (k := d) (by simp [stage, fresh])
      (Function.update_self ..) (fun c hc => Function.update_of_ne hc _ _) ?_
      (Nat.zero_le _) ?_ ?_
    · rw [word, charge_zero, sub_zero, barrier_charge I R a hd]
    · rw [word, triple, List.length_append, bank, length_run]
      omega
    · intro t _ ht
      rw [word, charge_zero, sub_zero, barrier_charge I R a (ht.trans hd)]
      have hscale := Int.mul_nonpos_of_nonpos_of_nonneg cap (Int.natCast_nonneg R)
      rw [add_mul] at hscale
      apply safe_of_le
      unfold scaled
      unfold d at ht
      omega
  let U : Finset (Fin m × Fin 6) := {a} ×ˢ univ
  have hnet : X3C.balance (insert a S) (T ∪ U) g = X3C.balance S T g + 5 := by
    have hdis : Disjoint T U := by
      refine disjoint_left.mpr fun f hf hU => ?_
      have heq : f.1 = a := mem_singleton.mp (mem_product.mp hU).1
      exact fresh (heq ▸ prior f hf)
    have hcard : U.card = 6 := by simp [U]
    simp only [X3C.balance, card_union_of_disjoint hdis, hcard, card_insert_of_notMem fresh]
    omega
  have safe : Safe R (scaled R (X3C.balance (insert a S) (T ∪ U) g)) := scaled_safe (by omega)
  refine prefixPlan.attach (a := .inl a) (Function.update_self ..) ?_ ?_ ?_
    (noncover_segment I hR a) safe.1 safe.2
  · simp [stage, triple, length_blocks]
  · intro c hc
    rw [show K c = stage I R S T g c from Function.update_of_ne hc _ _]
    exact stage_same a (fun b hb => by simp [hb])
      (fun b hb j => by simp [Ne.symm hb]) c hc
  · rw [word, charge_full _ le_rfl, sum_triple, barrier_charge I R a hd, hnet, scaled_add]
    omega

private theorem realize (hR : 0 < R) (h : I.Run S T g) : Realized I R S T g := by
  induction h with
  | start => exact begin_plan I R
  | launch _ a fresh prior cap ih => exact launch hR ih a fresh prior cap
  | gate _ cap ih => exact open_gate ih cap
  | pay prev e fresh active prior cap ih => exact pay prev ih e fresh active prior cap
  | privateArm _ a fresh prior cap ih => exact private_arm hR ih a fresh prior cap

/-- A completed schedule expands into a plan on the unary spider, with
the protected charge margin whenever the repetition factor is a multiple of eight. -/
theorem compile {I : X3C m r} {R : ℕ} (hR : 0 < R) (h : I.Run univ univ true) : Protected I R := by
  refine Plan.finish (realize hR h) ?_
  rintro (a|_|_) <;> simp [stage, word, triple, length_blocks]

end JoinOrder.Bottleneck.Unary

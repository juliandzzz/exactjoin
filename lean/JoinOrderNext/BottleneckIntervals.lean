import JoinOrderNext.BottleneckProtected

/-! Compiling prefixes and private intervals into genuine bushy plans. -/

namespace JoinOrder.Bottleneck.Unary

open Finset TreeData

variable {m r R : ℕ} {I : X3C m r} {a : Arm m} {i j k : ℕ}

def node (I : X3C m r) (R : ℕ) (a : Arm m) (x : Fin (word I R a).length) : Vertex I R :=
  some ⟨a,x⟩

/-- A private component on the half-open interval `[i,k)` of an arm. -/
def Segment (I : X3C m r) (R : ℕ) (a : Arm m) (i k : ℕ) : Prop :=
  ∃ (hi : i < (word I R a).length) (A : Finset (Vertex I R)),
    Stamped I R (node I R a ⟨i,hi⟩) A
      (charge (word I R a) k - charge (word I R a) i) ∧
    A.card = k-i ∧ none ∉ A ∧ ∀ b x, node I R b x ∈ A ↔ b = a ∧ i ≤ x.val ∧ x.val < k

private theorem update_charge (w : List ℤ) {i : ℕ} (hi : i < w.length) :
    charge w (i+1) = charge w i + w[i] := List.sum_take_succ w i hi

theorem Segment.one (hi : i < (word I R a).length) : Segment I R a i (i+1) := by
  refine ⟨hi,{node I R a ⟨i,hi⟩},?_,by simp,by simp [node],?_⟩
  · rw [update_charge _ hi,add_sub_cancel_left]
    exact Stamped.leaf _ _ _
  · intro b x
    by_cases h : b = a
    · subst b; simp [node,Fin.ext_iff]; omega
    · simp [node,h]

private theorem adjacent {A : Finset (Vertex I R)} (hj : j < (word I R a).length)
    (hne : i < j) (mem : ∀ b x, node I R b x ∈ A ↔ b = a ∧ i ≤ x.val ∧ x.val < j) :
    (tree I R).parent (node I R a ⟨j,hj⟩) ∈ A := by
  have h : j ≠ 0 := by omega
  change parent I R (node I R a ⟨j,hj⟩) ∈ A
  simp only [node,parent,dite_eq_right h]
  exact (mem a ⟨j-1,by omega⟩).mpr ⟨rfl,by simp; omega,by simp; omega⟩

def Cheap (I : X3C m r) (R : ℕ) (a : Arm m) (i k : ℕ) : Prop :=
  let w := interval (word I R a) (alpha m r R a) i k
  w ≤ 0 ∧ (8 ∣ R → -(R:ℤ) < 8*w →
    w = 1 - ((k-i:ℕ):ℤ) ∧ ∃ c, a = .inl c ∧ i = H m r R)

theorem Segment.join (h₁ : Segment I R a i j) (h₂ : Segment I R a j k)
    (hij : i < j) (hc : Cheap I R a i k) :
    Segment I R a i k := by
  obtain ⟨hi,A,blockA,ca,na,ma⟩ := h₁
  obtain ⟨hj,B,bb,cb,nb,mb⟩ := h₂
  have hjk : j < k := ((mb a ⟨j,hj⟩).mp bb.mem).2.2
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro (_|⟨b,x⟩) ha hb
    · exact na ha
    · exact (ma b x |>.mp ha).2.2.not_ge ((mb b x |>.mp hb).2.1)
  have htop : (tree I R).parent (node I R a ⟨i,hi⟩) ∉ A ∪ B := by
    change parent I R (node I R a ⟨i,hi⟩) ∉ A ∪ B
    simp only [parent,node,mem_union]
    split
    · simp [na,nb]
    · next hn =>
      have h₁ := ma a ⟨i-1,by omega⟩
      have h₂ := mb a ⟨i-1,by omega⟩
      simp only [node] at h₁ h₂
      rw [h₁,h₂]; simp; omega
  have cc : (A ∪ B).card = k-i := by rw [card_union_of_disjoint hd,ca,cb]; omega
  refine ⟨hi,A ∪ B,?_,cc,by simp [na,nb],?_⟩
  · have e := blockA.merge bb hd (adjacent hj hij ma) (.inr htop)
    rw [show charge (word I R a) k - charge (word I R a) i =
      (charge (word I R a) j - charge (word I R a) i) +
      (charge (word I R a) k - charge (word I R a) j) by omega]
    apply e
    change Shield _ _ _ (_ + (alpha m r R a i - (word I R a)[i]))
    have eq : charge (word I R a) j - charge (word I R a) i +
        (charge (word I R a) k - charge (word I R a) j) +
        (alpha m r R a i - (word I R a)[i]) = interval (word I R a) (alpha m r R a) i k := by
      rw [interval,update_charge _ hi]; omega
    rw [eq]
    refine ⟨hc.1,fun div early => ?_⟩
    obtain ⟨hw,c,rfl,mark⟩ := hc.2 div early
    rw [cc]
    exact ⟨hw,_,mem_union_left _ blockA.mem,.inr ⟨c,⟨i,hi⟩,mark,rfl⟩⟩
  · intro b x
    rw [mem_union,ma,mb]; by_cases h : b = a <;> simp [h]; omega

/-- Grow first outwards from a bank vertex, then backwards towards the hub. -/
theorem assemble (hij : i ≤ j) (hjk : j < k) (hk : k ≤ (word I R a).length)
    (out : ∀ t, j+1 < t → t ≤ k → Cheap I R a j t)
    (back : ∀ t, i ≤ t → t < j → Cheap I R a t k) :
    Segment I R a i k := by
  have fwd : ∀ t, j < t → t ≤ k → Segment I R a j t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => Segment.one (by omega)
    | succ t ht ih =>
      intro htk
      exact (ih (by omega)).join (Segment.one (by omega)) ht (out _ (by omega) htk)
  refine Nat.decreasingInduction' (P := fun t => Segment I R a t k) ?_ hij (fwd _ hjk le_rfl)
  intro t ht hit ih
  exact (Segment.one (by omega)).join ih (by omega) (back _ hit ht)

theorem make_bank (hR : 0 < R) (a : Fin m)
    (hk : (bank m r R).length ≤ k) (hmax : k ≤ (triple I R a).length)
    (hi : i ≤ H m r R)
    (back : ∀ t, i ≤ t → t < H m r R →
      interval (triple I R a) (base (H m r R)) t k ≤ -↑(R/8)) :
    Segment I R (.inl a) i k := by
  refine assemble hi (by rw [bank,length_run] at hk; omega) hmax ?_ ?_
  case refine_2 =>
    intro t ht hj
    have := back t ht hj
    simp only [Cheap,word,alpha]
    exact ⟨by omega,fun hdiv h => by omega⟩
  intro t ht _
  by_cases h : t ≤ (bank m r R).length
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    simp only [Cheap,word,alpha,private_bank I hR a d h]
    exact ⟨by omega,fun _ _ => ⟨by omega,a,rfl,trivial⟩⟩
  · have := private_payments I hR a (le_of_not_ge h)
    simp only [Cheap,word,alpha]
    exact ⟨by omega,fun _ _ => by omega⟩

theorem cover_segment (I : X3C m r) (hR : 0 < R) (a : Fin m) :
    Segment I R (.inl a) 0 (bank m r R).length := by
  refine make_bank hR a le_rfl (by simp [triple]) (Nat.zero_le _) ?_
  exact fun _ _ ht => (private_cover I hR a ht).1.trans (by omega)

theorem noncover_segment (I : X3C m r) (hR : 0 < R) (a : Fin m) :
    Segment I R (.inl a) (5*R + R/8) (triple I R a).length := by
  have h := room m r hR
  refine make_bank hR a (by simp [triple]) le_rfl (by omega) ?_
  exact fun _ hl ht => (private_noncover I hR a hl ht).1

/-- A hub prefix vector and its exact net. -/
def Plan (I : X3C m r) (R : ℕ) (K : Arm m → ℕ) (b : ℤ) : Prop :=
  ∃ A, Stamped I R none A b ∧ ∀ a x, node I R a x ∈ A ↔ x.val < K a

namespace Plan

variable {K K' : Arm m → ℕ} {b b' : ℤ}

theorem start (I : X3C m r) (R : ℕ) : Plan I R (fun _ => 0) 0 := by
  exact ⟨{none},Stamped.leaf _ _ _,by simp [node]⟩

theorem finish (h : Plan I R K b) (full : ∀ a, K a = (word I R a).length) :
    Protected I R := by
  obtain ⟨A,hb,hm⟩ := h
  have hu : A = univ := by
    apply eq_univ_of_forall
    rintro (_|⟨a,x⟩)
    · exact hb.mem
    · exact (hm a x).mpr (by rw [full]; exact x.isLt)
  subst A; exact hb.cert

theorem attach (h : Plan I R K b) (src : K a = i) (dst : K' a = k)
    (same : ∀ c, c ≠ a → K' c = K c)
    (val : b' = b + (charge (word I R a) k - charge (word I R a) i))
    (seg : Segment I R a i k) (cap : b' ≤ 0) (margin : 8 ∣ R → 8 * b' ≤ -(R : ℤ)) :
    Plan I R K' b' := by
  obtain ⟨A,blockA,ma⟩ := h
  obtain ⟨hi,S,bs,-,ns,ms⟩ := seg
  have hik : i < k := ((ms a ⟨i,hi⟩).mp bs.mem).2.2
  have hd : Disjoint A S := by
    apply disjoint_left.mpr
    rintro (_|⟨c,x⟩) ha hs
    · exact ns hs
    · obtain ⟨rfl,hx,-⟩ := (ms c x).mp hs
      exact hx.not_gt (src ▸ (ma c x).mp ha)
  have pa : (tree I R).parent (node I R a ⟨i,hi⟩) ∈ A := by
    change parent I R (node I R a ⟨i,hi⟩) ∈ A
    simp only [node,parent]
    split
    · exact blockA.mem
    · exact (ma a ⟨i-1,by omega⟩).mpr (by simp; omega)
  refine ⟨A ∪ S,?_,?_⟩
  · rw [val] at cap margin ⊢
    apply blockA.merge bs hd pa (.inl rfl)
    simp only [tree,sub_zero,add_zero]
    exact ⟨cap, fun hdiv h => ((margin hdiv).not_gt h).elim⟩
  · intro c x
    rw [mem_union,ma,ms]
    by_cases e : c = a
    · subst c; simp [src,dst]; omega
    · simp [e,same c e]

theorem walk (h : Plan I R K b) (src : K a = i) (dst : K' a = k)
    (same : ∀ c, c ≠ a → K' c = K c)
    (val : b' = b + (charge (word I R a) k - charge (word I R a) i))
    (le : i ≤ k) (hk : k ≤ (word I R a).length)
    (cap : ∀ t, i < t → t ≤ k → b + (charge (word I R a) t - charge (word I R a) i) ≤ 0)
    (margin : 8 ∣ R → ∀ t, i < t → t ≤ k →
      8 * (b + (charge (word I R a) t - charge (word I R a) i)) ≤ -(R:ℤ)) :
    Plan I R K' b' := by
  let update := fun j c => if c = a then j else K c
  have run : ∀ j, i ≤ j → j ≤ k →
      Plan I R (update j) (b + (charge (word I R a) j - charge (word I R a) i)) := by
    intro j hle
    induction j, hle using Nat.le_induction with
    | base =>
      have he : update i = K := by funext c; by_cases h : c = a <;> simp [update,h,src]
      simpa only [he, sub_self, add_zero] using fun _ : i ≤ k => h
    | succ j hj ih =>
      intro hjk
      exact (ih (by omega)).attach (a := a) (i := j) (k := j+1) (by simp [update])
        (by simp [update]) (by intro c hc; simp [update,hc]) (by omega)
        (Segment.one (by omega)) (cap _ (by omega) hjk) (fun hd => margin hd _ (by omega) hjk)
  have he : update k = K' := by
    funext c; by_cases h : c = a <;> simp [update,h,dst, same]
  rw [← he,val]
  exact run k le le_rfl

theorem buffer (I : X3C m r) (R : ℕ) :
    Plan I R (fun a => if a = .inr true then (Unary.buffer R).length else 0)
      (Unary.buffer R).sum := by
  let a : Arm m := .inr true
  have run : ∀ k ≤ (Unary.buffer R).length, ∃ A, Stamped I R none A (-(k:ℤ)) ∧
      A.card = k+1 ∧ ∀ c x, node I R c x ∈ A ↔ c = a ∧ x.val < k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, neg_zero]
      exact ⟨{none},Stamped.leaf _ _ _,by simp,by simp [node]⟩
    | succ k ih =>
      intro hk
      obtain ⟨A,blockA,ca,ma⟩ := ih (by omega)
      have ha : k < (word I R a).length := hk
      let y := node I R a ⟨k,ha⟩
      have nq : (tree I R).q y = -1 := by
        change (word I R a)[k] = -1
        have h := update_charge (word I R a) ha
        change charge (Unary.buffer R) (k+1) = charge (Unary.buffer R) k + (word I R a)[k] at h
        rw [buffer_charge,buffer_charge] at h
        rw [Unary.buffer,length_run] at hk; omega
      have hd : Disjoint A {y} := disjoint_singleton_right.mpr
        (fun h => (Nat.lt_irrefl k) (((ma a _).mp h).2))
      have pa : (tree I R).parent y ∈ A := by
        change parent I R (node I R a ⟨k,ha⟩) ∈ A
        simp only [node,parent]
        split
        · exact blockA.mem
        · exact (ma a ⟨k-1,by omega⟩).mpr ⟨rfl,by simp; omega⟩
      have cc : (A ∪ {y}).card = k+1+1 := by rw [card_union_of_disjoint hd,ca,card_singleton]
      refine ⟨A ∪ {y},?_,cc,?_⟩
      · rw [show -(↑(k+1:ℕ):ℤ) = -(k:ℤ) + (tree I R).q y by rw [nq]; omega]
        apply blockA.merge (Stamped.leaf _ _ _) hd pa (.inl rfl)
        rw [nq]
        change Shield _ _ _ (-↑k + -1 + (0 - 0))
        exact ⟨by omega,fun _ _ => ⟨by omega,none,mem_union_left _ blockA.mem,.inl rfl⟩⟩
      · intro c x
        rw [mem_union,ma,mem_singleton]
        by_cases e : c = a
        · subst c; simp [node,y,Fin.ext_iff]; omega
        · simp [e,node,y]
  obtain ⟨A,b,-,h⟩ := run _ le_rfl
  rw [sum_buffer]
  have len : (Unary.buffer R).length = R/4 := by simp [Unary.buffer]
  rw [← len]
  refine ⟨A,b,?_⟩
  intro c x; rw [h]; by_cases he : c = a <;> simp [he, a] at *

end Plan

end JoinOrder.Bottleneck.Unary

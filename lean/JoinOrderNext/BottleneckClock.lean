import JoinOrderNext.BottleneckBasic

/-! Time of arrival at a distinguished leaf. The clock comes from an arbitrary
bushy join tree, not a restriction of the plan space to candidate schedules. -/

namespace JoinOrder.Bottleneck

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Problem V}
  {w : Finset V → ℤ} {B : ℤ} {A S : Finset V} {h : V}

def Good (p : Problem V) (w : Finset V → ℤ) (B : ℤ) (A : Finset V) : Prop :=
  ∃ t, On p A t ∧ Within w B t

theorem Good.single (v : V) : Good p w B {v} :=
  ⟨.leaf v,⟨by simp, by simp, trivial⟩, trivial⟩

theorem Good.merge (a : Good p w B A) (b : Good p w B S)
    (hd : Disjoint A S) (he : HasCrossingEdge p A S) (hc : w (A ∪ S) ≤ B) :
    Good p w B (A ∪ S) := by
  obtain ⟨l,⟨rfl,hl,el⟩,cl⟩ := a
  obtain ⟨r,⟨rfl,hr,er⟩,cr⟩ := b
  refine ⟨.join l r, ⟨by simp, ?_, he, el, er⟩, ?_,cl,cr⟩
  · rw [JoinTree.leaves_join, List.nodup_append]
    exact ⟨hl,hr,fun x hx y hy e => disjoint_left.mp hd (List.mem_toFinset.mpr hx)
      (List.mem_toFinset.mpr (e ▸ hy))⟩
  · simpa only [JoinTree.leafSet_join] using hc

/-- A nontrivial block has a charged edge, even if its own price is tiny. -/
theorem Good.cherry (a : Good p w B A) :
    (∃ x, A = {x}) ∨ ∃ x ∈ A, ∃ y ∈ A, CrossAdj p x y ∧ w {x,y} ≤ B := by
  obtain ⟨t,ht,hw⟩ := a
  induction t generalizing A with
  | leaf x => exact .inl ⟨x,ht.1.symm.trans (by simp)⟩
  | join l r il ir =>
    obtain ⟨hl,hr,hu,_,⟨x,hx,y,hy,he⟩,_⟩ := joinChildren ht
    right
    rw [← hu]
    rcases il hl hw.2.1 with ⟨a,ha⟩ | ⟨u,hu,v,hv,h⟩
    · rcases ir hr hw.2.2 with ⟨b,hb⟩ | ⟨u,hu,v,hv,h⟩
      · rw [ha,mem_singleton] at hx
        rw [hb,mem_singleton] at hy
        subst a; subst b
        refine ⟨x,mem_union_left _ (ha ▸ mem_singleton_self _),
          y,mem_union_right _ (hb ▸ mem_singleton_self _),he,?_⟩
        simpa [ha,hb] using hw.1
      · exact ⟨u,mem_union_right _ hu,v,mem_union_right _ hv,h⟩
    · exact ⟨u,mem_union_left _ hu,v,mem_union_left _ hv,h⟩

/-- Prefixes include the hub at time zero. Only nonempty arrivals are tested. -/
structure Clock (p : Problem V) (w : Finset V → ℤ) (B : ℤ) (A : Finset V) (h : V) where
  time : V → ℕ
  start : time h = 0
  pos : ∀ v ∈ A, v ≠ h → 0 < time v
  arrives : ∀ v ∈ A, v ≠ h →
    Good p w B (A.filter fun x => time x = time v) ∧
    Good p w B (A.filter fun x => time x ≤ time v) ∧
    w (A.filter fun x => time x ≤ time v) ≤ B

private theorem Clock.extend (c : Clock p w B A h) (hh : h ∈ A)
    (hd : Disjoint A S) (hs : Good p w B S)
    (hu : Good p w B (A ∪ S)) (hw : w (A ∪ S) ≤ B) :
    Nonempty (Clock p w B (A ∪ S) h) := by
  let n := A.sup c.time + 1
  have lt : ∀ v ∈ A, c.time v < n := fun _ hv => Nat.lt_succ_of_le (le_sup hv)
  let f := fun x => if x ∈ A then c.time x else n
  have fa : ∀ x ∈ A, f x = c.time x := fun _ hx => ite_eq_left hx
  have fs : ∀ x ∈ S, f x = n := fun _ hx => ite_eq_right (disjoint_right.mp hd hx)
  refine ⟨f, (fa h hh).trans c.start, ?_, ?_⟩
  · intro v hv ne
    rcases mem_union.mp hv with ha|hb
    · rw [fa _ ha]; exact c.pos _ ha ne
    · rw [fs _ hb]; exact Nat.succ_pos _
  · intro v hv ne
    rcases mem_union.mp hv with ha|hb
    · have h₁ : (A ∪ S).filter (fun x => f x = f v) = A.filter (fun x => c.time x = c.time v) := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, fa _ hx, fa _ ha]
        · simp [hx,f,ha,(lt v ha).ne']
      have h₂ : (A ∪ S).filter (fun x => f x ≤ f v) = A.filter (fun x => c.time x ≤ c.time v) := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, fa _ hx, fa _ ha]
        · simp [hx,f,ha,not_le.mpr (lt v ha)]
      rw [h₁,h₂]; exact c.arrives v ha ne
    · rw [fs _ hb]
      have h₁ : (A ∪ S).filter (fun x => f x = n) = S := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, fa _ hx,(lt x hx).ne,disjoint_left.mp hd hx]
        · simp [f,hx]
      have h₂ : (A ∪ S).filter (fun x => f x ≤ n) = A ∪ S := by
        apply filter_true_of_mem
        intro x hx
        rcases mem_union.mp hx with ha|hs
        · rw [fa _ ha]; exact (lt _ ha).le
        · rw [fs _ hs]
      rw [h₁,h₂]; exact ⟨hs,hu,hw⟩

theorem Good.clock (a : Good p w B A) (hh : h ∈ A) : Nonempty (Clock p w B A h) := by
  obtain ⟨t,ht,hw⟩ := a
  induction t generalizing A with
  | leaf x =>
    have e : A = {x} := ht.1.symm.trans (by simp)
    rw [e,mem_singleton] at hh
    subst x
    refine ⟨fun _ => 0,rfl,?_,?_⟩ <;> simp [e]
  | join l r il ir =>
    obtain ⟨hl,hr,hu,hd,_⟩ := joinChildren ht
    have hgood : Good p w B A := ⟨_,ht,hw⟩
    have hc : w A ≤ B := ht.1 ▸ hw.1
    rw [← hu] at hh hgood hc ⊢
    rcases mem_union.mp hh with ha|hb
    · obtain ⟨c⟩ := il ha hl hw.2.1
      exact c.extend ha hd ⟨r,hr,hw.2.2⟩ hgood hc
    · obtain ⟨c⟩ := ir hb hr hw.2.2
      rw [union_comm] at hgood hc ⊢
      exact c.extend hb hd.symm ⟨l,hl,hw.2.1⟩ hgood hc

end JoinOrder.Bottleneck

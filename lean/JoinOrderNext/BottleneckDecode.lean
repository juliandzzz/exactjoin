import JoinOrderNext.BottleneckGadget
import JoinOrderNext.BottleneckCount

/-! Soundness without a schedule-normalization assumption. At the arrival time
of a positive vertex we keep the actual prefix; unpaid refunds of *other* events
can only increase its cost. Thus it suffices to discard their nonnegative excess. -/

namespace JoinOrder.Bottleneck.X3C

open Finset TreeData
-- Nested sum and product vertices require a larger structural equality instance.
set_option synthInstance.maxSize 512

variable {m r : ℕ} {I : X3C m r} {path : Bool} {A : Finset (Vertex m)}

private theorem edge_price {d : TreeData (Vertex m)} {x : Vertex m}
    (hx : x ≠ d.hub) (hp : d.parent x ≠ d.hub) :
    d.weight {x,d.parent x} = d.q x + d.base (d.parent x) := by
  have h := d.desc _ hx
  have h₁ := d.desc _ hp
  have ne : x ≠ d.parent x := fun e => h.ne (congrArg d.depth e.symm)
  have ne₁ : d.parent (d.parent x) ≠ x := fun e => (h₁.trans h).ne (congrArg d.depth e)
  have ne₂ : d.parent (d.parent x) ≠ d.parent x := fun e => h₁.ne (congrArg d.depth e)
  simp [weight,ne,ne₁,ne₂]

private theorem forbidden (x : Vertex m) (hx : x ≠ hub) (hp : parent path x ≠ hub)
    (hu : ∀ a, parent path x ≠ u a) :
    0 < (I.gadget path).weight {x, parent path x} := by
  change 0 < (I.gadget path).weight {x, (I.gadget path).parent x}
  rw [edge_price (d := I.gadget path) hx hp]
  change 0 < I.inc x + I.base (parent path x)
  rcases x with _|a|⟨e,_|_⟩|(_|_)
  · exact (hx rfl).elim
  · exact (hp rfl).elim
  · simp [inc,base,parent,v]
  · change 0 < (I.extra e + 1) + I.base (before path e)
    change ∀ a, before path e ≠ u a at hu
    unfold before at *
    split_ifs at *
    · simp [base,extra]; omega
    · exact (hu _ rfl).elim
  · simp [inc,base,parent,gate]; omega
  · exact (hp rfl).elim

private theorem private_top (ha : (I.gadget path).Fits A) (hh : hub ∉ A) :
    (∃ x, A = {x}) ∨ ∃ a : Fin m, u a ∈ A := by
  rcases Good.cherry ha with s | ⟨x,hx,y,hy,he,hc⟩
  · exact .inl s
  right
  by_contra! h
  have aux {a b} (hb : b ∈ A) (he : (I.gadget path).problem.Adj a b) :
      0 < (I.gadget path).weight {a,b} := by
    obtain ⟨ne,rfl⟩ := he
    exact forbidden _ ne (fun e => hh (e ▸ hb)) (fun i e => h i (e ▸ hb))
  rcases he with e|e
  · exact (aux hy e).not_ge hc
  · rw [pair_comm] at hc; exact (aux hx e).not_ge hc

private theorem bank_present (closed : ∀ x ∈ A, (∀ a, x ≠ u a) → parent path x ∈ A)
    (e : Slot m) (hv : v e ∈ A) : u e.1 ∈ A := by
  obtain ⟨a,⟨j,hj⟩⟩ := e
  induction j with
  | zero =>
    have := closed _ hv (by simp [v,u])
    simpa [parent,before,v] using this
  | succ j ih =>
    have h := closed _ hv (by simp [v,u])
    by_cases hp : path = true
    · have h₁ : z (a,⟨j,by omega⟩) ∈ A := by simpa [parent,before,v,hp] using h
      exact ih (by omega) (closed _ h₁ (by simp [z,u]))
    · simpa [parent,before,v,hp] using h

private theorem singleton_at (ha : (I.gadget path).Fits A) (hh : hub ∉ A)
    (x : Vertex m) (hx : x ∈ A)
    (hc : x = gate ∨ ∃ e, x = v e ∧ u e.1 ∉ A) : A = {x} := by
  rcases private_top ha hh with ⟨a,rfl⟩|⟨a,hu⟩
  · rw [mem_singleton] at hx; rw [hx]
  have closed : ∀ y ∈ A, (∀ i, y ≠ u i) → parent path y ∈ A := by
    intro y hy ne
    by_contra h
    exact ne a (top_unique ha hy hu (.inr h) (.inr hh))
  rcases hc with rfl|⟨e,rfl,hn⟩
  · exact (hh (closed gate hx (by simp [gate,u]))).elim
  · exact (hn (bank_present closed e hx)).elim

variable (I path)

private def fee (A : Finset (Vertex m)) (e : Slot m) : ℤ :=
  (if v e ∈ A then I.extra e + 1 else 0) + (if z e ∈ A then -I.extra e else 0)

private def toll (r : ℕ) (A : Finset (Vertex m)) : ℤ :=
  (if gate ∈ A then (r:ℤ) else 0) + (if refund ∈ A then -(r+5*(m:ℤ)) else 0)

private theorem ledger (A : Finset (Vertex m)) :
    (I.gadget path).net A = toll r A + (∑ e : Slot m, fee I A e) -
      (univ.filter fun a : Fin m => u a ∈ A).card := by
  have h : (I.gadget path).net A = ∑ x : Vertex m, if x ∈ A then I.inc x else 0 := by
    rw [sum_ite_mem, univ_inter]; rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have hh : (∑ a : Fin m, if u a ∈ A then (-1:ℤ) else 0) =
      -((univ.filter fun a : Fin m => u a ∈ A).card : ℤ) := by
    rw [← sum_filter, sum_const]; simp
  simp only [Fintype.sum_unique, Fintype.sum_bool, inc, ite_self, zero_add, hh]
  unfold toll fee
  simp only [u,v,z,gate,refund]
  abel

theorem full_weight : (I.gadget path).weight univ = 0 := by
  have h : (I.gadget path).weight univ = (I.gadget path).net univ := by
    exact sum_congr rfl fun v _ => ite_eq_left (mem_univ _)
  rw [h,ledger]
  have he (e) : fee I univ e = 1 := by simp [fee]
  simp [toll,he,Slot]; ring

variable {I path}

private theorem fee_lower (ha : (I.gadget path).Fits A) (hh : hub ∈ A) (e : Slot m) :
    (if v e ∈ A then (1:ℤ) else 0) ≤ fee I A e := by
  by_cases hv : v e ∈ A
  · have hn : 0 ≤ I.extra e := by unfold extra; omega
    simp [fee,hv]; split <;> omega
  · have hz : z e ∉ A := fun h => hv (ha.closed hh h)
    simp [fee,hv,hz]

private theorem counts (ha : (I.gadget path).Fits A) (hh : hub ∈ A)
    (hc : (I.gadget path).net A ≤ 0) :
    (gate ∈ A → refund ∉ A →
      r + (univ.filter fun e : Slot m => v e ∈ A).card ≤ (univ.filter fun a : Fin m => u a ∈ A).card) ∧
    (∀ e, v e ∈ A → z e ∉ A →
      5*(m-r)+I.label e + (univ.filter fun f : Slot m => v f ∈ A).card ≤
        (univ.filter fun a : Fin m => u a ∈ A).card + 5*m) := by
  rw [ledger] at hc
  have hall := sum_le_sum (s := univ) (fun e _ => fee_lower ha hh e)
  rw [sum_boole] at hall
  constructor
  · intro h₁ h₂
    have hg : toll r A = r := by simp [toll,h₁,h₂]
    omega
  · intro e hv hz
    have lower : (∑ f : Slot m, ((if v f ∈ A then (1:ℤ) else 0) +
        (if e = f then I.extra e else 0))) ≤ ∑ f : Slot m, fee I A f := by
      apply sum_le_sum
      intro f _
      by_cases he : e = f
      · subst f; simp [fee,hv,hz]; omega
      · rw [ite_eq_right he,add_zero]; exact fee_lower ha hh f
    rw [sum_add_distrib, sum_boole, sum_ite_eq_of_mem univ e (fun _ => I.extra e) (mem_univ _)] at lower
    have hg : -(5*(m:ℤ)) ≤ toll r A := by
      by_cases hr : refund ∈ A
      · have ht : gate ∈ A := ha.closed hh hr
        simp [toll,hr,ht]
      · simp [toll,hr]; split <;> omega
    unfold extra at lower; omega

/-- Extract the two X3C counting tests from an unrestricted valid plan. -/
theorem trace_of_fits (h : (I.gadget path).Fits univ) : Nonempty I.Trace := by
  obtain ⟨c⟩ := Good.clock h (mem_univ (hub : Vertex m))
  let seen := fun x => univ.filter (fun y => c.time y ≤ c.time x)
  let same := fun x => univ.filter (fun y => c.time y = c.time x)
  have hubSeen (x) : hub ∈ seen x := by simp [seen,c.start]
  have now (x) : x ∈ seen x := by simp [seen]
  have full (x) (hx : x ≠ hub) : (I.gadget path).Fits (seen x) :=
    (c.arrives x (mem_univ _) hx).2.1
  have bound (x) (hx : x ≠ hub) : (I.gadget path).net (seen x) ≤ 0 := by
    rw [← (full x hx).hub_weight (hubSeen x)]
    exact (c.arrives x (mem_univ _) hx).2.2
  have alone (x) (hx : x ≠ hub) (hkey : x = gate ∨ ∃ e, x = v e ∧ u e.1 ∉ same x) :
      ∀ y, c.time y = c.time x → y = x := by
    have hh : hub ∉ same x := by
      have ht := c.pos x (mem_univ _) hx
      simp [same,c.start,ht.ne]
    have eq : same x = {x} := singleton_at (I := I) (path := path)
      (c.arrives x (mem_univ _) hx).1 hh x (by simp) hkey
    intro y hy
    exact mem_singleton.mp (eq ▸ (show y ∈ same x by simp [same,hy]) : y ∈ {x})
  have solo (e : Slot m) (he : c.time (u e.1) < c.time (v e)) :
      ∀ y, c.time y = c.time (v e) → y = v e :=
    alone _ (by simp [hub,v]) (.inr ⟨e,rfl,by simp [same,he.ne]⟩)
  refine ⟨fun a => c.time (u a), fun e => c.time (v e), c.time gate, ?_, ?_, ?_, ?_⟩
  · intro e
    have hs := full (v e) (by simp [hub,v])
    have hbank := bank_present (path := path) (A := seen (v e))
      (fun _ hx _ => hs.closed (hubSeen _) hx) e (now _)
    exact (mem_filter.mp hbank).2
  · intro e f he _ hef
    have eq := solo e he (v f) hef.symm
    simpa [v] using eq.symm
  · have ne : (gate : Vertex m) ≠ hub := by simp [hub,gate]
    have nr : refund ∉ seen (gate : Vertex m) := by
      intro hr
      have le := (mem_filter.mp hr).2
      have hf := full (refund : Vertex m) (by simp [hub,refund])
      have ge : gate ∈ seen (refund : Vertex m) := hf.closed (hubSeen _) (now _)
      have eq := alone gate ne (.inl rfl) refund (le.antisymm (mem_filter.mp ge).2)
      simp [refund,gate] at eq
    have out := (counts (full gate ne) (hubSeen gate) (bound gate ne)).1 (now gate) nr
    simpa [seen] using out
  · intro e he
    have ne : v e ≠ hub := by simp [v,hub]
    have nz : z e ∉ seen (v e) := by
      intro hz
      have hf := full (z e) (by simp [z,hub])
      have ge : v e ∈ seen (z e) := hf.closed (hubSeen _) (now _)
      have eq := solo e he (z e) ((mem_filter.mp hz).2.antisymm (mem_filter.mp ge).2)
      simp [z,v] at eq
    have out := (counts (full _ ne) (hubSeen _) (bound _ ne)).2 e (now _) nz
    simpa [seen] using out

theorem cover_of_fits (h : (I.gadget path).Fits univ) : ∃ A, I.Cover A := by
  obtain ⟨t⟩ := trace_of_fits h
  exact t.decode

end JoinOrder.Bottleneck.X3C

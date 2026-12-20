import JoinOrderNext.H2NegativeAlign

/-! # Simultaneous normalization of costs and rank-prefix scores

The option `none` is an independent terminal with multiplier zero and charge
`1/(-r)`. Its total cost is exactly the prefix score divided by `-r`, even
when arbitrary foreign jobs follow. One invocation of uniform IK therefore
controls both objectives with the very same selected core order.
-/

namespace JoinOrder.H2.Negative
open AlgebraComplete Spine
open scoped Classical
noncomputable section

variable {A : Type*}

structure Core (A : Type*) where
  jobs : List A
  keep : A → Bool
  req : A → A → Prop
  fixed : jobs.filter keep = jobs
  nodup : jobs.Nodup
  unique : ∀ a ∈ jobs, ∀ b ∈ jobs, ∀ c ∈ jobs, req a b → req a c → b = c

def Core.Valid (D : Core A) (xs : List A) : Prop :=
  (xs.filter D.keep).Perm D.jobs ∧ (xs.filter D.keep).Pairwise (fun a b => ¬ D.req a b)

structure Normal (D : Core A) (op : A → SpineOp) (r : ℚ) (L : List A) : Prop where
  fixed : L.filter D.keep = L
  perm : L.Perm D.jobs
  legal : L.Pairwise (fun a b => ¬ D.req a b)
  charge : ∀ xs, D.Valid xs → ∃ ys : List A, ys.filter D.keep = L ∧
    ys.filter (other D.keep) = xs.filter (other D.keep) ∧ (word op ys).C ≤ (word op xs).C
  score : ∀ p s, D.Valid (p ++ s) → ∃ u v : List A, (u ++ v).filter D.keep = L ∧
    u.filter (other D.keep) = p.filter (other D.keep) ∧
    v.filter (other D.keep) = s.filter (other D.keep) ∧ H op r u ≤ H op r p

private def tag (k : A → Bool) : Option A → Bool
  | none => false
  | some a => k a

private def stop (op : A → SpineOp) {r : ℚ} (hr : r < 0) : Option A → SpineOp
  | none => ⟨0, 1 / (-r), le_rfl, (one_div_pos.mpr (neg_pos.mpr hr)).le⟩
  | some a => op a

private theorem stop_map (op : A → SpineOp) {r : ℚ} (hr : r < 0) (xs : List A) :
    word (stop op hr) (xs.map some) = word op xs := by
  induction xs <;> simp_all [stop]

private theorem stop_cost (op : A → SpineOp) {r : ℚ} (hr : r < 0) (p s : List A) :
    (-r) * (word (stop op hr) (p.map some ++ none :: s.map some)).C = H op r p := by
  have h := hr.ne
  simp [stop_map, stop, H]; field_simp; ring

private theorem lift_filter (k : A → Bool) (xs : List A) :
    (xs.map some).filter (tag k) = (xs.filter k).map some := by
  rw [List.filter_map]; rfl

private theorem lift_other (k : A → Bool) (xs : List A) :
    (xs.map some).filter (other (tag k)) = (xs.filter (other k)).map some := by
  rw [List.filter_map]; rfl

private theorem map_inj {xs ys : List A} (h : xs.map some = ys.map some) : xs = ys :=
  List.map_injective_iff.mpr (fun _ _ => Option.some.inj) h

private theorem untag {xs : List (Option A)} (h : none ∉ xs) : ∃ ys : List A, xs = ys.map some := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, rfl⟩ := ih (fun g => h (List.mem_cons_of_mem _ g))
    cases a with
    | none => exact (h (by simp)).elim
    | some a => exact ⟨a :: ys, rfl⟩

private theorem untag_other {k : A → Bool} {xs : List (Option A)} {w : List A}
    (h : xs.filter (other (tag k)) = w.map some) :
    ∃ ys : List A, xs = ys.map some ∧ ys.filter (other k) = w := by
  have hn : none ∉ xs := by
    intro h0
    have e : none ∈ xs.filter (other (tag k)) := List.mem_filter.mpr ⟨h0, rfl⟩
    simp [h] at e
  obtain ⟨ys, rfl⟩ := untag hn
  exact ⟨ys, rfl, map_inj ((lift_other k ys).symm.trans h)⟩

private theorem split_stop {k : A → Bool} {xs : List (Option A)} {u v : List A}
    (h : xs.filter (other (tag k)) = u.map some ++ none :: v.map some) :
    ∃ p s : List A, xs = p.map some ++ none :: s.map some ∧
      p.filter (other k) = u ∧ s.filter (other k) = v := by
  obtain ⟨x, y, rfl, hx, hy⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨z, w, rfl, hz, _, hw⟩ := List.filter_eq_cons_iff.mp hy
  obtain ⟨p, hp, hu⟩ := untag_other (k := k) (xs := x ++ z) (w := u)
    (by rw [List.filter_append, hx, List.filter_eq_nil_iff.mpr hz, List.append_nil])
  obtain ⟨s, rfl, hv⟩ := untag_other hw
  exact ⟨p, s, by rw [← hp, List.append_assoc], hu, hv⟩

/-- A fixed core order works for every interleaving and for every cut of
every interleaving; foreign orders and multiplicities may vary. -/
theorem normalize (D : Core A) (op : A → SpineOp) {r : ℚ} (hr : r < 0)
    {seed : List A} (feas : D.Valid seed) : ∃ L, Normal D op r L := by
  let k := tag D.keep
  let R : Option A → Option A → Prop := fun x y =>
    match x, y with
    | some a, some b => D.req a b
    | _, _ => False
  let req := fun x y => k x = true ∧ k y = true ∧ R x y
  have uq : ∀ a ∈ D.jobs.map some, ∀ b ∈ D.jobs.map some, ∀ c ∈ D.jobs.map some,
      req a b → req a c → b = c := by
    intro a ha b hb c hc e g
    obtain ⟨a, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb₀, rfl⟩ := List.mem_map.mp hb
    obtain ⟨c, hc₀, rfl⟩ := List.mem_map.mp hc
    exact congrArg some (D.unique _ ha₀ _ hb₀ _ hc₀ e.2.2 g.2.2)
  obtain ⟨bs, ik⟩ := IK.normalizeUniform (stop op hr) k req (D.jobs.map some)
    (D.nodup.map (fun _ _ => Option.some.inj)) uq
  have run (xs : List (Option A)) (ys : List A) (fe : D.Valid ys)
      (fil : xs.filter k = (ys.filter D.keep).map some) :
      ∃ zs : List (Option A), zs.filter k = bs.flatten ∧ zs.filter (other k) = xs.filter (other k) ∧
        (word (stop op hr) zs).C ≤ (word (stop op hr) xs).C ∧
        bs.flatten.Perm (D.jobs.map some) ∧ bs.flatten.Pairwise (fun a b => ¬ R a b) := by
    have perm : (xs.filter k).Perm (D.jobs.map some) := by rw [fil]; exact fe.1.map _
    have legal : (xs.filter k).Pairwise (fun a b => ¬ R a b) := by
      rw [fil, List.pairwise_map]; exact fe.2
    have h : xs.Pairwise (fun a b => ¬ req a b) :=
      (List.pairwise_filter.mp legal).imp (fun l h => l h.1 h.2.1 h.2.2)
    have fix : (D.jobs.map some).filter k = D.jobs.map some := by
      rw [show k = tag D.keep from rfl, lift_filter, D.fixed]
    obtain ⟨zs, pe, le, fr, co, eq, _⟩ := ik xs (by rw [fix]; exact perm) h
      (fun _ _ _ _ e => e.1.trans e.2.1.symm)
    refine ⟨zs, eq.symm, fr, co, ?_, ?_⟩
    · rw [eq]; exact (pe.filter k).trans perm
    · rw [eq]; apply List.pairwise_filter.mpr
      exact le.imp (fun l ha hb h => l ⟨ha, hb, h⟩)
  obtain ⟨_, _, _, _, pe, le⟩ := run (seed.map some) seed feas (lift_filter _ _)
  obtain ⟨L, eq⟩ := untag (xs := bs.flatten) (by rw [pe.mem_iff]; simp)
  rw [eq] at pe le
  have perm : L.Perm D.jobs := by
    simpa [List.filterMap_map, Function.comp_def] using (pe.filterMap id)
  have fixed : L.filter D.keep = L := List.filter_eq_self.mpr fun a ha =>
    List.filter_eq_self.mp D.fixed a (perm.subset ha)
  refine ⟨L, fixed, perm, List.pairwise_map.mp le, ?_, ?_⟩
  · intro xs hx
    obtain ⟨zs, hz, hf, co, _⟩ := run (xs.map some) xs hx (lift_filter _ _)
    change zs.filter (other (tag D.keep)) = _ at hf
    rw [lift_other] at hf
    obtain ⟨ys, rfl, he⟩ := untag_other hf
    rw [stop_map, stop_map] at co
    exact ⟨ys, map_inj ((lift_filter D.keep ys).symm.trans (hz.trans eq)), he, co⟩
  · intro p s hps
    have fil : (p.map some ++ none :: s.map some).filter k =
        ((p ++ s).filter D.keep).map some := by
      simp [k, lift_filter, tag]
    obtain ⟨zs, hz, hf, co, _⟩ := run _ _ hps fil
    have hf' : zs.filter (other (tag D.keep)) =
        (p.filter (other D.keep)).map some ++ none :: (s.filter (other D.keep)).map some := by
      rw [hf, List.filter_append, lift_other, List.filter_cons_of_pos (by rfl), lift_other]
    obtain ⟨u, v, rfl, eu, ev⟩ := split_stop hf'
    refine ⟨u, v, map_inj ?_, eu, ev, ?_⟩
    · rw [← eq, ← hz]
      simp [k, lift_filter, tag]
    · rw [← stop_cost op hr, ← stop_cost op hr]
      exact mul_le_mul_of_nonneg_left co (neg_pos.mpr hr).le

end
end JoinOrder.H2.Negative

import JoinOrderNext.H2Flat

/-! # Compiling locked outer tapes
The inward fold separates a strictly negative prefix from a tape that
normalizes at or above zero under every choice. Nonnegative free jobs
pass the prefix unchanged, including jobs of rank zero. A mandatory
step that crosses zero must have consumed the entire prefix, so it can
be committed as a path block independently of all later choices. -/

namespace JoinOrder.H2.Cutoff
noncomputable section
variable {A : Type*}

private def parts : Tape A → List (Block A) × Tape A
  | [] => ([], [])
  | .path a :: s =>
    let (l, t) := parts s
    let w := pool a l
    if ∀ b ∈ w, rank b < 0 then (w, t) else ([], w.map Step.path ++ t)
  | .free a :: s =>
    let (l, t) := parts s
    if rank a < 0 then (put a l, t) else (l, .free a :: t)

/-- Make all contracting jobs mandatory. The remaining free occurrences
are exactly the nonnegative jobs, still in input order. -/
def chunks (s : Tape A) : Tape A :=
  let (l, t) := parts s
  l.map Step.path ++ t

variable {s t p q : Tape A} {a : Block A} {l u : List (Block A)}

private structure Valid (s : Tape A) (l : List (Block A)) (t : Tape A) : Prop where
  neg : ∀ b ∈ l, rank b < 0
  ord : Ordered l
  high : ∀ {q u}, Divide t q u → High 0 (norm q)
  size : l.length + t.length ≤ s.length
  free : freeList t = (freeList s).filter (fun b => decide (0 ≤ rank b))
  pack : ∀ {p u}, Locked s p u → ∃ q, Divide t q u ∧ norm p = l ++ norm q
  unpack : ∀ {q u}, Divide t q u → ∃ p, Locked s p u ∧ norm p = l ++ norm q

private theorem pool_cases (a : Block A) (hn : ∀ b ∈ l, rank b < 0) :
    ((∀ b ∈ pool a l, rank b < 0) ∧
      ∀ v, High 0 v → pool a (l ++ v) = pool a l ++ v) ∨
    ∃ b, 0 ≤ rank b ∧ pool a l = [b] ∧ ∀ v, pool a (l ++ v) = pool b v := by
  induction l generalizing a with
  | nil =>
    by_cases ha : rank a < 0
    · exact .inl ⟨by simpa [pool], fun _ hv => hv.pool_of_low ha.le⟩
    · exact .inr ⟨a, not_lt.mp ha, rfl, fun _ => rfl⟩
  | cons b l ih =>
    have hn' : ∀ x ∈ l, rank x < 0 := fun _ hx => hn _ (List.mem_cons_of_mem _ hx)
    by_cases h : rank b < rank a
    · simpa only [pool, ite_eq_left h, List.cons_append] using ih (fuse a b) hn'
    · have ha := (not_lt.mp h).trans_lt (hn b List.mem_cons_self)
      left
      simp only [pool, ite_eq_right h, List.cons_append]
      exact ⟨by simpa [ha] using hn, fun _ _ => trivial⟩

private theorem pool_size (a : Block A) (l : List (Block A)) :
    (pool a l).length ≤ l.length + 1 := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [pool]; split
    · exact Nat.le_succ_of_le (ih _)
    · exact le_rfl

private theorem put_perm (a : Block A) (l : List (Block A)) : (put a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    rw [put]; split
    · exact (ih.cons b).trans (.swap a b l)
    · exact .refl _

private theorem put_after (ha : 0 ≤ rank a) (hn : ∀ b ∈ l, rank b < 0) (v : List (Block A)) :
    put a (l ++ v) = l ++ put a v := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h := (hn b List.mem_cons_self).trans_le ha
    rw [List.cons_append, put, ite_eq_left h, List.cons_append,
      ih (fun _ hx => hn _ (List.mem_cons_of_mem _ hx))]

private theorem Valid.pathNeg (h : Valid s l t) (hn : ∀ b ∈ pool a l, rank b < 0)
    (hp : ∀ v, High 0 v → pool a (l ++ v) = pool a l ++ v) :
    Valid (.path a :: s) (pool a l) t := by
  refine ⟨hn, h.ord.pool _, h.high, ?_, h.free, ?_, ?_⟩
  · have := h.size
    have hlen := pool_size a l
    simp only [List.length_cons]; omega
  · rintro p u ⟨hd, hu⟩
    cases hd with
    | path _ hd =>
      obtain ⟨q, hq, eq⟩ := h.pack ⟨hd, hu⟩
      exact ⟨q, hq, by rw [norm_cons, eq]; exact hp _ (h.high hq)⟩
  · intro q u hq
    obtain ⟨p, ⟨hd, hu⟩, eq⟩ := h.unpack hq
    exact ⟨.path a :: p, ⟨.path _ hd, hu⟩, by rw [norm_cons, eq]; exact hp _ (h.high hq)⟩

private theorem Valid.pathNonneg (h : Valid s l t) {b : Block A} (hb : 0 ≤ rank b)
    (hp : ∀ v, pool a (l ++ v) = pool b v) :
    Valid (.path a :: s) [] (.path b :: t) := by
  refine ⟨by simp, .nil, ?_, ?_, h.free, ?_, ?_⟩
  · intro q u hd
    cases hd with
    | path _ hd => exact (h.high hd).pool_of_high hb
  · have := h.size
    simp only [List.length_nil, List.length_cons]; omega
  · rintro p u ⟨hd, hu⟩
    cases hd with
    | path _ hd =>
      obtain ⟨q, hq, eq⟩ := h.pack ⟨hd, hu⟩
      exact ⟨.path b :: q, .path _ hq, by rw [norm_cons, eq]; exact hp _⟩
  · intro q u hq
    cases hq with
    | path _ hq =>
      obtain ⟨p, ⟨hd, hu⟩, eq⟩ := h.unpack hq
      exact ⟨.path a :: p, ⟨.path _ hd, hu⟩, by rw [norm_cons, eq]; exact hp _⟩

private theorem Valid.freeNeg (h : Valid s l t) (ha : rank a < 0) :
    Valid (.free a :: s) (put a l) t := by
  refine ⟨?_, h.ord.put _, h.high, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp ((put_perm _ _).mem_iff.mp hb) with rfl | hm
    · exact ha
    · exact h.neg _ hm
  · have := h.size
    rw [(put_perm _ _).length_eq, List.length_cons, List.length_cons]; omega
  · change freeList t = (a :: freeList s).filter (fun b => decide (0 ≤ rank b))
    simp [ha.not_ge, h.free]
  · rintro p u ⟨hd, hu⟩
    cases hd with
    | pre _ hd =>
      obtain ⟨q, hq, eq⟩ := h.pack ⟨hd, hu⟩
      exact ⟨q, hq, by rw [norm_cons, eq]; exact (h.high hq).put_append ha.le l⟩
    | post _ _ => exact (ha.not_ge (hu _ List.mem_cons_self)).elim
  · intro q u hq
    obtain ⟨p, ⟨hd, hu⟩, eq⟩ := h.unpack hq
    refine ⟨.free a :: p, ⟨.pre _ hd, hu⟩, ?_⟩
    rw [norm_cons, eq]; exact (h.high hq).put_append ha.le l

private theorem Valid.freeNonneg (h : Valid s l t) (ha : 0 ≤ rank a) :
    Valid (.free a :: s) l (.free a :: t) := by
  refine ⟨h.neg, h.ord, ?_, ?_, ?_, ?_, ?_⟩
  · intro q u hd
    cases hd with
    | pre _ hd =>
      exact fun _ hb => (h.high hd).cons ha _ ((put_perm a _).mem_iff.mp hb)
    | post _ hd => exact h.high hd
  · simpa [← Nat.add_assoc] using h.size
  · change a :: freeList t = (a :: freeList s).filter (fun b => decide (0 ≤ rank b))
    simp [ha, h.free]
  · rintro p u ⟨hd, hu⟩
    cases hd with
    | pre _ hd =>
      obtain ⟨q, hq, eq⟩ := h.pack ⟨hd, hu⟩
      exact ⟨.free a :: q, .pre _ hq, by rw [norm_cons, eq]; exact put_after ha h.neg _⟩
    | post _ hd =>
      obtain ⟨q, hq, eq⟩ := h.pack ⟨hd, hu.tail⟩
      exact ⟨q, .post _ hq, eq⟩
  · intro q u hq
    cases hq with
    | pre _ hq =>
      obtain ⟨p, ⟨hd, hu⟩, eq⟩ := h.unpack hq
      exact ⟨.free a :: p, ⟨.pre _ hd, hu⟩, by rw [norm_cons, eq]; exact put_after ha h.neg _⟩
    | post _ hq =>
      obtain ⟨p, ⟨hd, hu⟩, eq⟩ := h.unpack hq
      exact ⟨p, ⟨.post _ hd, hu.cons ha⟩, eq⟩

private theorem valid (s : Tape A) : Valid s (parts s).1 (parts s).2 := by
  induction s with
  | nil =>
    refine ⟨by simp [parts], .nil, ?_, le_rfl, rfl, ?_, ?_⟩
    · intro q u hd; cases hd; simp [High]
    · rintro p u ⟨hd, _⟩; cases hd; exact ⟨[], .nil, rfl⟩
    · intro q u hd; cases hd; exact ⟨[], ⟨.nil, by simp [High]⟩, rfl⟩
  | cons e s ih =>
    obtain ⟨l, t, eq⟩ : ∃ l t, parts s = (l, t) := ⟨_, _, rfl⟩
    rw [eq] at ih
    cases e with
    | path a =>
      rcases pool_cases a ih.neg with ⟨hn, hp⟩ | ⟨b, hb, he, hp⟩
      · simpa only [parts, eq, ite_eq_left hn] using ih.pathNeg hn hp
      · simpa [parts, eq, he, hb.not_gt] using ih.pathNonneg hb hp
    | free a =>
      by_cases ha : rank a < 0
      · simpa only [parts, eq, ite_eq_left ha] using ih.freeNeg ha
      · simpa only [parts, eq, ite_eq_right ha] using ih.freeNonneg (not_lt.mp ha)

private theorem divide_paths (l : List (Block A)) :
    Divide (l.map Step.path ++ t) q u ↔ ∃ w, Divide t w u ∧ q = l.map Step.path ++ w := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.cons_append]
    constructor
    · intro hd
      cases hd with
      | path _ hd =>
        obtain ⟨w, hw, rfl⟩ := ih.mp hd
        exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact .path _ (ih.mpr ⟨_, hw, rfl⟩)

private theorem norm_paths (ho : Ordered l) (hn : ∀ b ∈ l, rank b < 0) (hh : High 0 (norm q)) :
    norm (l.map Step.path ++ q) = l ++ norm q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hi : High (rank a) (l ++ norm q) := by
      intro x hx
      rcases List.mem_append.mp hx with hm | hm
      · exact ho.high _ hm
      · exact (hn a List.mem_cons_self).le.trans (hh _ hm)
    rw [List.map_cons, List.cons_append, norm_cons,
      ih ho.tail (fun _ hx => hn _ (List.mem_cons_of_mem _ hx))]
    exact hi.pool_of_low le_rfl

private theorem freeList_chunks (s : Tape A) :
    freeList (chunks s) = (freeList s).filter (fun b => decide (0 ≤ rank b)) := by
  change freeList ((parts s).1.map Step.path ++ (parts s).2) = _
  rw [← (valid s).free]
  generalize (parts s).1 = l
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem chunks_length (s : Tape A) : (chunks s).length ≤ s.length := by
  change ((parts s).1.map Step.path ++ (parts s).2).length ≤ _
  rw [List.length_append, List.length_map]
  exact (valid s).size

theorem chunks_unique (h : FreeUnique s) : FreeUnique (chunks s) := by
  change (freeList (chunks s)).Nodup
  rw [freeList_chunks]
  exact List.Nodup.filter _ h

theorem chunks_high (s : Tape A) (a : Block A) (ha : Step.free a ∈ chunks s) : 0 ≤ rank a := by
  have hm : a ∈ freeList (chunks s) := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
  rw [freeList_chunks] at hm
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem Locked.to_chunks (h : Locked s p u) : ∃ q, Divide (chunks s) q u ∧ run p = run q := by
  have hv := valid s
  obtain ⟨w, hw, he⟩ := hv.pack h
  refine ⟨(parts s).1.map Step.path ++ w, (divide_paths _).mpr ⟨w, hw, rfl⟩, ?_⟩
  exact congrArg eval (he.trans (norm_paths hv.ord hv.neg (hv.high hw)).symm)

theorem Divide.of_chunks (h : Divide (chunks s) q u) : ∃ p, Locked s p u ∧ run p = run q := by
  have hv := valid s
  obtain ⟨w, hw, rfl⟩ := (divide_paths (parts s).1 (t := (parts s).2)).mp h
  obtain ⟨p, hp, he⟩ := hv.unpack hw
  exact ⟨p, hp, congrArg eval (he.trans (norm_paths hv.ord hv.neg (hv.high hw)).symm)⟩

end
end JoinOrder.H2.Cutoff

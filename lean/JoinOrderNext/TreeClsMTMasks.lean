import JoinOrderNext.TreeClsMTMeasure

/-!
# Active masks along maximum-touch grammar paths

The real sites and dummy labels of a mask determine all its nonpendants. For pendants,
a split at a nonpendant never separates a task from its parent (`Rooted.cut`). Hence the
same global cutoff works on both sides, with only the inner terminal bit changing.
-/

namespace JoinOrder.TreeClsMT.State

open Finset

variable {V : Type*} [DecidableEq V]

/-- The mask is exactly reconstructed from its compact parameters at this cutoff and bit. -/
def AtCut (s : State V) (G : Rooted V) (ord : V → ℕ) (H : ℕ) (τ : Bool) : Prop :=
  s = ofCut G ord s.t (s.W G) s.J H τ

def Compact (s : State V) (G : Rooted V) (ord : V → ℕ) : Prop :=
  ∃ H τ, s.AtCut G ord H τ

variable {G : Rooted V} {s : State V} {ord : V → ℕ} {H : ℕ} {τ : Bool} {i : V}

/-- In the reverse direction, decoding a core set disjoint from the other two kinds of
labels recovers it exactly. The terminal and dummy projections hold by definition. -/
theorem W_ofCut (t : V) {A J : Finset V} (hd : Disjoint A (J ∪ G.pend)) :
    (ofCut G ord t A J H τ).W G = A := by
  ext v
  have h := fun hv : v ∈ A => disjoint_left.mp hd hv
  simp only [ofCut, W, mem_sdiff, mem_union, mem_filter] at h ⊢
  grind only

theorem atCut_ofCut (t : V) {A J : Finset V} (hd : Disjoint A (J ∪ G.pend)) :
    (ofCut G ord t A J H τ).AtCut G ord H τ := by
  rw [AtCut, W_ofCut t hd]
  rfl

private theorem atCut_iff (hs : s.Proper G) :
    s.AtCut G ord H τ ↔ ∀ v ∈ G.pend, (v ∈ s.S ↔
      ord v < H ∧ G.par v ∈ s.W G ∧ (G.par v ≠ s.t ∨ τ)) := by
  constructor
  · intro h v hv
    have hj := disjoint_left.mp hs.disj.symm hv
    simpa [ofCut, W, hv, hj] using Finset.ext_iff.mp (congrArg State.S h) v
  · intro h
    suffices he : s.S = (ofCut G ord s.t (s.W G) s.J H τ).S from
      congrArg (fun S => State.mk s.t S s.J) he
    ext v
    by_cases hv : v ∈ G.pend
    · have hj := disjoint_left.mp hs.disj.symm hv
      simpa [ofCut, W, hv, hj] using h v hv
    · by_cases hj : v ∈ s.J
      · simp [ofCut, hj, hs.sub hj]
      · simp [ofCut, W, hv, hj]

private theorem parent_not_pendant {v : V} (hv : v ∈ G.pend) : G.par v ∉ G.pend := by
  intro hp
  have hne := ne_of_mem_of_not_mem (G.self v) (G.parent v (ne_of_mem_of_not_mem hv G.internal))
  have hc := (G.cut (G.par v) v hne).mp (G.self _)
  rw [G.leaf _ hp] at hc
  exact hne (mem_singleton.mp hc)

theorem compact_initial [Fintype V] (G : Rooted V) (ord : V → ℕ) :
    (initial G).Compact G ord := by
  refine ⟨G.pend.sup ord + 1, true, (atCut_iff (proper_initial G)).mpr ?_⟩
  intro v hv
  have hlt : ord v < G.pend.sup ord + 1 := Nat.lt_succ_of_le (le_sup hv)
  simp [initial, W, hlt, parent_not_pendant hv]

/-- Removing the greatest active pendant changes the exclusive cutoff to its index. -/
theorem AtCut.tail (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : i ∈ s.L G)
    (ho : ∀ j ∈ s.L G, ord j ≤ ord i) (hinj : Set.InjOn ord ↑G.pend) :
    (s.tail i).AtCut G ord (ord i) τ := by
  have ha := (atCut_iff hs).mp h
  obtain ⟨his, hip⟩ := mem_inter.mp hi
  have hiH := ((ha i hip).mp his).1
  have hw : (s.tail i).W G = s.W G := by
    ext v
    by_cases he : v = i
    · subst v; simp [State.tail, W, hip]
    · simp [State.tail, W, he]
  apply (atCut_iff (hs.tail hi)).mpr
  intro v hv
  rw [hw]
  change v ∈ s.S.erase i ↔ _
  rw [mem_erase]
  constructor
  · rintro ⟨hne, hvs⟩
    have hle := ho v (mem_inter.mpr ⟨hvs, hv⟩)
    exact ⟨lt_of_le_of_ne hle (fun he => hne (hinj hv hip he)), ((ha v hv).mp hvs).2⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨fun he => hlt.ne (congrArg ord he), (ha v hv).mpr ⟨hlt.trans hiH, hp⟩⟩

private theorem inside (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i)
    {v : V} (hv : v ∈ G.pend) :
    v ∈ s.S ∩ G.cone i ↔ ord v < H ∧ G.par v ∈ s.W G ∩ G.cone i := by
  rw [mem_inter, mem_inter, (atCut_iff hs).mp h v hv,
    ← G.cut i v (ne_of_mem_of_not_mem hv hi.2.1)]
  constructor
  · exact fun ⟨⟨hl, hw, _⟩, hc⟩ => ⟨hl, hw, hc⟩
  · rintro ⟨hl, hw, hc⟩
    exact ⟨⟨hl, hw, .inl (ne_of_mem_of_not_mem hc hi.2.2.1)⟩, hc⟩

private theorem outside (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i)
    {v : V} (hv : v ∈ G.pend) :
    v ∈ s.S \ G.cone i ↔ ord v < H ∧ G.par v ∈ s.W G \ G.cone i ∧ (G.par v ≠ s.t ∨ τ) := by
  rw [mem_sdiff, mem_sdiff, (atCut_iff hs).mp h v hv,
    ← G.cut i v (ne_of_mem_of_not_mem hv hi.2.1)]
  exact ⟨fun ⟨⟨hl, hw, ht⟩, hc⟩ => ⟨hl, ⟨hw, hc⟩, ht⟩,
    fun ⟨hl, ⟨hw, hc⟩, ht⟩ => ⟨⟨hl, hw, ht⟩, hc⟩⟩

theorem AtCut.cx (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i)
    (hr : i ∉ s.J) : (s.cx G i).AtCut G ord H true := by
  apply (atCut_iff (hs.cx hi hr)).mpr
  intro v hv
  have hm := inside h hs hi hv
  simp only [State.cx, W, mem_sdiff, mem_union, mem_inter] at hm ⊢
  grind only

theorem AtCut.cz (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.cz G i).AtCut G ord H τ := by
  apply (atCut_iff (hs.cz hi)).mpr
  intro v hv
  have hm := outside h hs hi hv
  have hvn := ne_of_mem_of_not_mem hv hi.2.1
  have hii := G.self i
  simp only [State.cz, W, mem_sdiff, mem_union, mem_insert] at hm ⊢
  grind only

theorem AtCut.px (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.px G i).AtCut G ord H false := by
  apply (atCut_iff (hs.px hi)).mpr
  intro v hv
  have hm := inside h hs hi hv
  have hvn := ne_of_mem_of_not_mem hv hi.2.2.2.2.2.1
  have hp := hi.2.2.2.2.1
  simp only [State.px, W, mem_sdiff, mem_union, mem_insert, mem_inter] at hm ⊢
  grind only

theorem AtCut.pz (h : s.AtCut G ord H τ) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.pz G i).AtCut G ord H τ := by
  apply (atCut_iff (hs.pz hi)).mpr
  intro v hv
  have hm := outside h hs hi hv
  simp only [State.pz, W, mem_sdiff, mem_union] at hm ⊢
  grind only

namespace Compact

theorem tail (h : s.Compact G ord) (hs : s.Proper G) (hi : i ∈ s.L G)
    (ho : ∀ j ∈ s.L G, ord j ≤ ord i) (hinj : Set.InjOn ord ↑G.pend) :
    (s.tail i).Compact G ord := by
  obtain ⟨_, τ, hc⟩ := h
  exact ⟨ord i, τ, hc.tail hs hi ho hinj⟩

theorem cx (h : s.Compact G ord) (hs : s.Proper G) (hi : s.Entrance G i)
    (hr : i ∉ s.J) : (s.cx G i).Compact G ord := by
  obtain ⟨H, _, hc⟩ := h
  exact ⟨H, true, hc.cx hs hi hr⟩

theorem cz (h : s.Compact G ord) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.cz G i).Compact G ord := by
  obtain ⟨H, τ, hc⟩ := h
  exact ⟨H, τ, hc.cz hs hi⟩

theorem px (h : s.Compact G ord) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.px G i).Compact G ord := by
  obtain ⟨H, _, hc⟩ := h
  exact ⟨H, false, hc.px hs hi⟩

theorem pz (h : s.Compact G ord) (hs : s.Proper G) (hi : s.Entrance G i) :
    (s.pz G i).Compact G ord := by
  obtain ⟨H, τ, hc⟩ := h
  exact ⟨H, τ, hc.pz hs hi⟩

end Compact

end JoinOrder.TreeClsMT.State

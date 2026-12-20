module

public import JoinOrderNext.SubcubicTTN.Envelope
public import JoinOrderNext.SubcubicTTN.Complete

@[expose] public section

/-! Exact ranks and closing schedules for three complete binary limbs. -/

namespace JoinOrder.SubcubicTTN

/-- Cutting one of the three central edges leaves one height-h limb
and the center together with the other two, a height-(h+1) limb. -/
def tripod (h : ℕ) : Closed where
  left := complete (h+1)
  right := complete h
  fullLeft := complete_holes _
  fullRight := complete_holes _
  branch := by simp

theorem tripod_nodes (h : ℕ) : (tripod h).nodes + 2 = 3 * 2^(h+1) := by
  have h₁ := complete_nodes h
  have h₂ := complete_nodes (h+1)
  rw [pow_succ _ (h+1)] at h₂
  simp only [Closed.nodes, tripod]
  omega

private theorem side_complete {h : ℕ} {a u : Limb} (hs : Side (complete h) a u)
    (ha : h ≤ a.rank) : u.rank = a.rank := by
  induction h generalizing a with
  | zero => change a = u at hs; subst u; rfl
  | succ h ih =>
    rw [complete, Side] at hs
    rcases hs with hl | hr
    · have he : (Limb.fork (complete h) a).rank = a.rank := by
        rw [Limb.rank, complete_rank]; unfold reg; split <;> omega
      exact (ih hl (by omega)).trans he
    · have he : (Limb.fork a (complete h)).rank = a.rank := by
        rw [Limb.rank, complete_rank]; unfold reg; split <;> omega
      exact (ih hr (by omega)).trans he

theorem tripod_root {h : ℕ} {u : Limb} (hu : (tripod h).Root u) : u.rank = h+1 := by
  change Same (complete (h+1)) (complete h) .tip u at hu
  rcases root_iff.mp hu with hl | hr
  · rw [complete, Side] at hl
    have hh : Side (complete h) (complete (h+1)) u := hl.elim id id
    exact (side_complete hh (by simp)).trans (complete_rank _)
  · exact (side_complete hr (by simp)).trans (complete_rank _)

@[simp] theorem tripod_rank (h : ℕ) : (tripod h).minRank = h+1 := by
  obtain ⟨_, hu, he⟩ := (tripod h).minRank_spec
  exact he.symm.trans (tripod_root hu)

/-- Close at a child of the last limb: contract the center-side block
with (B_h,v) while holding only its d-object, then attach the other B_h. -/
theorem tripod_close {d h p q W : ℕ} (hp : Plan d (complete (h+2)) p)
    (hq : Plan d (complete h) q) (hl : d + L d ≤ W) (h₁ : p ≤ W)
    (h₂ : d + q ≤ W) (hd : 2 ≤ d) : ∃ w ≤ W, (tripod (h+1)).Achieves d w := by
  have first := (hq.fuse (complete_holes _)).1
  have second := Plan.join (c := .right (complete h) .here) first hp
  simp only [Ctx.fill, Limb.holes, complete_holes, zero_add] at second
  have cut : Same (tripod (h+1)).left (tripod (h+1)).right (complete h)
      (.fork (complete h) (complete (h+2))) := Same.swap.trans Same.fork
  refine ⟨_, ?_, _, _, _, _, cut, hq, second, rfl⟩
  have := close_bill hd
  simp only [peak, merge, Nat.reduceAdd, pow_one]
  unfold L at *
  omega

end JoinOrder.SubcubicTTN

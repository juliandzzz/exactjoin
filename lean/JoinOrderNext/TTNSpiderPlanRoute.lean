import JoinOrderNext.TTNSpiderPlanOrder
import Mathlib.Tactic.DeriveFintype

/-!
# Legal hub paths

A route grows a connected support from the hub. Its moves record the entire sibling
at each binary merge, including a possible preassembled off-hub cherry.
-/

namespace JoinOrder.TTN.Spider

inductive Vertex (I : Type) where
  | hub
  | mid (i : I)
  | tip (i : I)
  deriving DecidableEq, Fintype

open Vertex Move

variable {I : Type} [DecidableEq I]

def operand : Move I → Finset (Vertex I)
  | .start i => {mid i}
  | .finish i => {tip i}
  | .pack i => {mid i, tip i}

def Ready (X : Finset (Vertex I)) : Move I → Prop
  | .finish i => mid i ∈ X
  | _ => True

inductive Route : List (Move I) → Finset (Vertex I) → Prop
  | nil : Route [] {hub}
  | snoc {xs X a} : Route xs X → Disjoint X (operand a) → Ready X a →
      Route (xs ++ [a]) (X ∪ operand a)

namespace Route

variable {xs : List (Move I)} {X : Finset (Vertex I)}

theorem hub_mem (h : Route xs X) : hub ∈ X := by
  induction h with
  | nil => simp
  | snoc _ _ _ ih => exact Finset.mem_union_left _ ih

theorem mid_mem (h : Route xs X) (i : I) : mid i ∈ X ↔ start i ∈ xs ∨ pack i ∈ xs := by
  induction h with
  | nil => simp
  | @snoc _ _ a _ _ _ ih => cases a <;> simp [operand, ih] <;> grind

theorem tip_mem (h : Route xs X) (i : I) : tip i ∈ X ↔ finish i ∈ xs ∨ pack i ∈ xs := by
  induction h with
  | nil => simp
  | @snoc _ _ a _ _ _ ih => cases a <;> simp [operand, ih] <;> grind

theorem tip_mid (h : Route xs X) (i : I) (ht : tip i ∈ X) : mid i ∈ X := by
  induction h with
  | nil => simp at ht
  | @snoc _ _ a _ _ hr ih =>
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Finset.mem_union_left _ (ih ht)
    cases a <;> simp [operand, Ready] at hr ht ⊢ <;> grind

theorem nodup (h : Route xs X) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @snoc l X a h hd _ ih =>
    have ha : a ∉ l := by
      cases a with
      | start i =>
        exact fun hm => Finset.disjoint_left.mp hd ((h.mid_mem i).mpr (.inl hm)) (by simp [operand])
      | pack i =>
        exact fun hm => Finset.disjoint_left.mp hd ((h.mid_mem i).mpr (.inr hm)) (by simp [operand])
      | finish i =>
        exact fun hm => Finset.disjoint_left.mp hd ((h.tip_mem i).mpr (.inl hm)) (by simp [operand])
    simpa [List.nodup_append_comm (l₁ := l)] using List.nodup_cons.mpr (And.intro ha ih)

theorem pack_excludes (h : Route xs X) (i : I) (hp : pack i ∈ xs) :
    start i ∉ xs ∧ finish i ∉ xs := by
  induction h with
  | nil => simp at hp
  | @snoc l X a h hd _ ih =>
    have hm := h.mid_mem i
    have ht := h.tip_mem i
    cases a <;> simp [operand] at hd hp ⊢ <;> grind

variable [Fintype I]

/-- The selected arms are determined by *any* complete route; none need be fixed a priori. -/
theorem perm (c : I → ℚ) (h : Route xs Finset.univ) :
    ∃ A : Finset I, (schedule c A).Perm xs := by
  let A := Finset.univ.filter fun i => start i ∈ xs
  refine ⟨A, List.perm_of_nodup_nodup_toFinset_eq (schedule_nodup c A) h.nodup ?_⟩
  ext a
  obtain (⟨i⟩ | ⟨i⟩ | ⟨i⟩) := a <;> simp [A]
  all_goals
    have hm := (h.mid_mem i).mp (Finset.mem_univ _)
    have ht := (h.tip_mem i).mp (Finset.mem_univ _)
    have he := h.pack_excludes i
    grind

end Route

variable [Fintype I] (c : I → ℚ)

/-- A prefix of a sorted schedule never needs to finish a not-yet-started arm. -/
private theorem route_prefix (hc : ∀ i, 2 < c i) (A : Finset I) (xs : List (Move I))
    (hn : xs.Nodup) (hs : xs.Pairwise fun a b => rank c a ≤ rank c b)
    (hm : ∀ a ∈ xs, a ∈ schedule c A)
    (hf : ∀ i, finish i ∈ xs → start i ∈ xs) : ∃ X, Route xs X := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨_, .nil⟩
  | append_singleton ys a ih =>
    have ha : a ∈ schedule c A := hm _ (by simp)
    have hys : ∀ b ∈ ys, b ∈ schedule c A := fun b hb => hm _ (by simp [hb])
    rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons] at hn
    obtain ⟨hs, _, hlast⟩ := List.pairwise_append.mp hs
    have hf' (i : I) (hi : finish i ∈ ys) : start i ∈ ys := by
      have hf0 := hf i (by simp [hi])
      have h := hlast _ hi a (by simp)
      rcases List.mem_append.mp hf0 with ht | ht
      · exact ht
      · obtain rfl := List.mem_singleton.mp ht
        simp only [rank] at h
        linarith [hc i]
    obtain ⟨X, h⟩ := ih hn.2 hs hys hf'
    refine ⟨_, Route.snoc h ?_ ?_⟩
    · have hnot := hn.1
      cases a with
      | start i =>
        have hne : pack i ∉ ys :=
          fun hi => ((pack_mem_schedule c).mp (hys _ hi)) ((start_mem_schedule c).mp ha)
        simp [operand, h.mid_mem, hnot, hne]
      | pack i =>
        have hne : start i ∉ ys :=
          fun hi => ((pack_mem_schedule c).mp ha) ((start_mem_schedule c).mp (hys _ hi))
        have hne' : finish i ∉ ys := fun hi => hne (hf' i hi)
        simp [operand, h.mid_mem, h.tip_mem, hnot, hne, hne']
      | finish i =>
        have hne : pack i ∉ ys :=
          fun hi => ((pack_mem_schedule c).mp (hys _ hi)) ((finish_mem_schedule c).mp ha)
        simp [operand, h.tip_mem, hnot, hne]
    · cases a with
      | start | pack => trivial
      | finish i =>
        have hi := hf i (by simp)
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hi
        exact (h.mid_mem i).mpr (.inl hi)

theorem schedule_route (hc : ∀ i, 2 < c i) (A : Finset I) :
    Route (schedule c A) Finset.univ := by
  obtain ⟨X, h⟩ := route_prefix c hc A _ (schedule_nodup c A) (schedule_sorted c hc A)
    (fun _ hm => hm) (by simp)
  have he : X = Finset.univ := by
    ext v
    cases v <;> simp [h.hub_mem, h.mid_mem, h.tip_mem, or_not]
  exact he ▸ h

end JoinOrder.TTN.Spider

import JoinOrderNext.TTNCyclicJunction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat

/-!
# Equal-cardinality Product Partition on uniform-bond `K_{2,2m}`

There is no bound on the number of cherries in the decision predicate. The
affordable matching number, with the minimum final cut charge subtracted from the
strict cap, is two on every constructed instance, regardless of feasibility.
-/

namespace JoinOrder.TTN.Cyclic

open Finset JoinTree

variable {V : Type} [DecidableEq V] [Fintype V]

/-- All nontrivial cuts are candidates for the last-step lower bound. -/
def rootCharges (G : Network V) : Set ℕ :=
  {n | ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ n = G.price S Sᶜ * G.size univ}

noncomputable def rootFloor (G : Network V) : ℕ := sInf (rootCharges G)

def cherryCharge (G : Network V) (e : V × V) : ℕ :=
  G.price {e.1} {e.2} * G.size ({e.1} ∪ {e.2})

def Affordable (G : Network V) (U : ℚ) (M : Finset (V × V)) : Prop :=
  M ⊆ G.edges ∧
  (M : Set (V × V)).Pairwise (fun e f => Disjoint ({e.1, e.2} : Finset V) {f.1, f.2}) ∧
  (↑(∑ e ∈ M, cherryCharge G e) : ℚ) < U - rootFloor G

namespace Instance

variable {I : Type} [Fintype I] [DecidableEq I] (D : Instance I)

omit [Fintype I] in
private theorem star_insert (a : Bool) (S : Finset I) (i : I) :
    star a S ∪ {Sum.inr i} = star a (insert i S) := by
  ext (b | j) <;> simp

private theorem attach (a : Bool) (S : Finset I) (i : I) :
    D.net.price (star a S) {.inr i} * D.net.size (star a S ∪ {.inr i}) =
      D.K * ∏ j ∈ insert i S, D.b j := by
  rw [D.net.price_eq (D.cross_item a S i), star_insert, D.size_star]
  change D.d * _ = _
  unfold K
  ring

/-- Any enumeration suffices: every proper prefix costs at most `E`. -/
private theorem side_plan (a : Bool) (S : Finset I) (h : S.card ≤ D.m) :
    ∃ t, Legal D.net t ∧ t.leafSet = star a S ∧
      D.net.work t ≤ S.card * D.E + D.K * ∏ i ∈ S, D.b i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.leaf (.inl a), trivial, by simp [star], Nat.zero_le _⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨t, ht, hs, hw⟩ := ih (by omega)
    refine ⟨.join t (.leaf (.inr i)), ⟨ht, trivial, ?_, ?_⟩, ?_, ?_⟩
    · simp [hs, hi]
    · rw [leafSet_leaf, hs, D.cross_item]; simp
    · rw [leafSet_join, leafSet_leaf, hs, star_insert]
    · rw [Network.work, Network.work, leafSet_leaf, hs, D.attach, card_insert_of_notMem hi, add_mul]
      have hb := D.prefix_bound (S := S) (by omega)
      omega

private theorem meeting_legal (S : Finset I) :
    (D.net.cross (star false S) (star true Sᶜ)).Nonempty := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by
    rw [D.count]; have := D.hm; omega)
  by_cases hi : i ∈ S
  · exact ⟨edge (true, i), mem_filter.mpr ⟨mem_image_of_mem edge (mem_univ _),
      Or.inr ⟨item_mem.mpr hi, hub_mem.mpr rfl⟩⟩⟩
  · exact ⟨edge (false, i), mem_filter.mpr ⟨mem_image_of_mem edge (mem_univ _),
      Or.inl ⟨hub_mem.mpr rfl, item_mem.mpr (mem_compl.mpr hi)⟩⟩⟩

theorem partition_iff : D.Partition ↔
    ∃ S : Finset I, S.card = D.m ∧ (∏ i ∈ S, D.x i) = ∏ i ∈ Sᶜ, D.x i := by
  apply exists_congr
  intro S
  apply and_congr_right
  intro _
  have h := (prod_mul_prod_compl S D.x).trans D.square
  constructor
  · intro hs
    rw [hs, sq] at h
    exact hs.trans (Nat.eq_of_mul_eq_mul_left D.s_pos h).symm
  · intro he
    rw [← he, ← sq] at h
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) h

theorem completeness (h : D.Partition) : Passes D.net D.U := by
  obtain ⟨S, hc, hp⟩ := h
  have hc' : Sᶜ.card = D.m := by rw [card_compl, D.count, hc]; omega
  have hp' : (∏ i ∈ Sᶜ, D.x i) = D.s := by
    have h := (prod_mul_prod_compl S D.x).trans D.square
    rw [hp, sq] at h
    exact Nat.eq_of_mul_eq_mul_left D.s_pos h
  obtain ⟨l, hl, hS, hwl⟩ := D.side_plan false S hc.le
  obtain ⟨r, hr, hT, hwr⟩ := D.side_plan true Sᶜ hc'.le
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  refine ⟨.join l r, ⟨hl, hr, ?_, ?_⟩, ?_, ?_⟩
  · rw [hS, hT]; exact star_disjoint.mpr hd
  · rw [hS, hT]; exact D.meeting_legal S
  · rw [leafSet_join, hS, hT, star_cover]
  · rw [D.passes_iff, Network.work, hS, hT, D.meeting_full_charge hd (union_compl S)]
    rw [D.prod_b, hc, hp, ← mul_assoc, ← B] at hwl
    rw [D.prod_b, hc', hp', ← mul_assoc, ← B] at hwr
    have hE := D.prefix_budget
    rw [mul_assoc] at hE
    rw [mul_add D.B, mul_left_comm D.B 4]
    have := D.B_pos
    omega

/-- Unrestricted decision equivalence for the constructed network. -/
theorem reduction_iff :
    (∃ S : Finset I, S.card = D.m ∧ (∏ i ∈ S, D.x i) = ∏ i ∈ Sᶜ, D.x i) ↔
      Passes D.net D.U :=
  D.partition_iff.symm.trans ⟨D.completeness, D.soundness⟩

private theorem root_witness : D.Z ∈ rootCharges D.net := by
  let S := star false (∅ : Finset I)
  have h : Sᶜ = star true (univ : Finset I) := by
    ext (b | i)
    · cases b <;> simp [S]
    · simp [S]
  refine ⟨S, ⟨.inl false, hub_mem.mpr rfl⟩, ?_, ?_⟩
  · rw [h]; exact ⟨.inl true, hub_mem.mpr rfl⟩
  · have hc := D.meeting_full_charge (S := ∅) (T := univ) (by simp) (by simp)
    have hu : S ∪ star true (univ : Finset I) = univ := by rw [← h, union_compl]
    rw [h, ← hu]
    exact hc.symm

theorem rootFloor_isLeast : IsLeast (rootCharges D.net) (rootFloor D.net) :=
  ⟨Nat.sInf_mem ⟨D.Z, D.root_witness⟩, fun _ h => Nat.sInf_le h⟩

theorem rootFloor_le : rootFloor D.net ≤ D.Z := Nat.sInf_le D.root_witness

private theorem cherry_le (a : Bool) (i : I) : cherryCharge D.net (edge (a, i)) ≤ D.E := by
  have h := D.attach a ∅ i
  have hsing : star a (∅ : Finset I) = {.inl a} := by simp [star]
  rw [hsing] at h
  unfold cherryCharge
  change D.net.price {.inl a} {.inr i} * D.net.size ({.inl a} ∪ {.inr i}) ≤ _
  rw [h]
  apply D.prefix_bound
  simpa using (show 1 < D.m from D.hm)

private theorem two_affordable {i j : I} (hne : i ≠ j) :
    Affordable D.net D.U {edge (false, i), edge (true, j)} := by
  have he : edge (false, i) ≠ edge (true, j) := by simp [edge]
  refine ⟨?_, ?_, ?_⟩
  · intro e h
    rcases mem_insert.mp h with rfl | h
    · exact mem_image_of_mem edge (mem_univ _)
    · rw [mem_singleton.mp h]; exact mem_image_of_mem edge (mem_univ _)
  · intro e h f h' hne'
    simp only [mem_coe, mem_insert, mem_singleton] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
      simp_all [edge, hne.symm]
  · rw [lt_sub_iff_add_lt, ← Nat.cast_add, D.passes_iff,
      sum_insert (by simpa using he), sum_singleton]
    have hE := D.prefix_budget
    rw [mul_assoc] at hE
    have hsmall : D.E ≤ D.m * D.E := Nat.le_mul_of_pos_left _ (by have := D.hm; omega)
    have h₁ := D.cherry_le false i
    have h₂ := D.cherry_le true j
    have := D.rootFloor_le
    have := D.B_pos
    rw [mul_add D.B]
    omega

private theorem matching_le_two {M : Finset (Vertex I × Vertex I)} (h : Affordable D.net D.U M) :
    M.card ≤ 2 := by
  let hubs := (univ : Finset Bool).image (Sum.inl : Bool → Vertex I)
  have hm : Set.MapsTo Prod.fst (M : Set (Vertex I × Vertex I)) (hubs : Set (Vertex I)) := by
    intro e he
    obtain ⟨⟨a, i⟩, _, rfl⟩ := mem_image.mp (h.1 he)
    exact mem_image_of_mem _ (mem_univ a)
  have hi : Set.InjOn Prod.fst (M : Set (Vertex I × Vertex I)) := by
    intro e he f hf hef
    by_contra hn
    have hd := h.2.1 he hf hn
    exact disjoint_left.mp hd (mem_insert_self _ _) (by rw [hef]; simp)
  have hc : hubs.card ≤ 2 := card_image_le.trans (by simp)
  exact (card_le_card_of_injOn Prod.fst hm hi).trans hc

/-- The matching budget is exactly two, even when no passing plan exists. -/
theorem affordable_matching_two :
    IsGreatest {k | ∃ M, Affordable D.net D.U M ∧ M.card = k} 2 := by
  constructor
  · obtain ⟨i, j, h⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card I by
      rw [D.count]; have := D.hm; omega)
    exact ⟨_, D.two_affordable h, by simp [edge]⟩
  · rintro k ⟨M, ha, rfl⟩
    exact D.matching_le_two ha

end Instance

end JoinOrder.TTN.Cyclic

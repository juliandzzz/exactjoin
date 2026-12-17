import JoinOrderNext.TreeClsMTCore
import JoinOrderNext.TreeClsMTProducts

/-!
# Joint encoding of the core regions of exact-scale memo entries

Each port gets one representative. A single shared array records the boundary
edges labeled by port, including two records for an edge between regions. The
linear bound on this array avoids paying a separate `c`-edge budget per port.
-/

namespace JoinOrder.TreeClsMT.Core

open Finset

variable {V : Type*} [Fintype V] {K : SimpleGraph V} {k c : ℕ}

/-- All ordered families of disjoint nonempty connected core supports. -/
noncomputable def regionTuples (K : SimpleGraph V) (k : ℕ) : Finset (Fin k → Finset V) := by
  classical
  exact univ.filter fun R => (∀ i, Connected K (R i)) ∧ Pairwise fun i j => Disjoint (R i) (R j)

theorem mem_regionTuples {R : Fin k → Finset V} :
    R ∈ regionTuples K k ↔ (∀ i, Connected K (R i)) ∧ Pairwise fun i j => Disjoint (R i) (R j) := by
  classical
  simp [regionTuples]

private theorem exists_reps {R : Fin k → Finset V} (hR : R ∈ regionTuples K k) :
    ∃ r : Fin k → V, ∀ i, r i ∈ R i := by
  have h : ∀ i, (R i).Nonempty := fun i =>
    nonempty_coe_sort.mp ((mem_regionTuples.mp hR).1 i).nonempty
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

private theorem ports_le_vertices {R : Fin k → Finset V} (hR : R ∈ regionTuples K k) :
    k ≤ Fintype.card V := by
  obtain ⟨r, hr⟩ := exists_reps hR
  have hi : Function.Injective r := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp ((mem_regionTuples.mp hR).2 hn) (hr i) (he.symm ▸ hr j)
  simpa using Fintype.card_le_of_injective r hi

variable [DecidableEq V] [DecidableRel K.Adj] {S T : Finset V} {v : V}

/-- A path inside `S` leaving `T` would cross a boundary of `T` that is internal to `S`. -/
private theorem subset_of_boundary_subset (hs : Connected K S) (hvs : v ∈ S) (hvt : v ∈ T)
    (hb : boundary K T ⊆ boundary K S) : S ⊆ T := by
  intro w hw
  by_contra hn
  obtain ⟨p⟩ := hs.preconnected ⟨v, hvs⟩ ⟨w, hw⟩
  obtain ⟨d, _, hin, hout⟩ := p.exists_boundary_dart {x | x.val ∈ T} hvt hn
  have he : (d.toProd.1.val, d.toProd.2.val) ∈ boundary K T :=
    mem_boundary.mpr ⟨hin, hout, d.adj⟩
  exact (mem_boundary.mp (hb he)).2.1 d.toProd.2.property

/-- One vertex and the oriented edge boundary determine a connected region. -/
theorem eq_of_boundary_eq (hs : Connected K S) (ht : Connected K T) (hvs : v ∈ S)
    (hvt : v ∈ T) (hb : boundary K S = boundary K T) : S = T :=
  Subset.antisymm (subset_of_boundary_subset hs hvs hvt hb.ge)
    (subset_of_boundary_subset ht hvt hvs hb.le)

/-- The label retains which region to reconstruct from each list of boundary edges. -/
def labeledBoundary (K : SimpleGraph V) [DecidableRel K.Adj] (R : Fin k → Finset V) :
    Finset (Fin k × V × V) :=
  univ.biUnion fun i => (boundary K (R i)).image (Prod.mk i)

theorem mem_labeledBoundary {R : Fin k → Finset V} {i : Fin k} {e : V × V} :
    (i, e) ∈ labeledBoundary K R ↔ e ∈ boundary K (R i) := by
  simp [labeledBoundary]

theorem card_labeledBoundary_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c)
    {R : Fin k → Finset V} (hR : R ∈ regionTuples K k) :
    (labeledBoundary K R).card ≤ 2 * k + c - 2 := by
  obtain ⟨hconn, hd⟩ := mem_regionTuples.mp hR
  have hle : (labeledBoundary K R).card ≤ ∑ i, (boundary K (R i)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have h := sum_card_boundary_le hK hc hl hconn hd
  rw [← Nat.cast_sum] at h
  omega

/-- Embed the set in a fixed number of slots. Unused slots contain `none`, even
when the set or the underlying alphabet is empty. -/
private theorem exists_slots {α : Type*} (s : Finset α) {m : ℕ} (hm : s.card ≤ m) :
    ∃ f : Fin m → Option α, ∀ a, (∃ j, f j = some a) ↔ a ∈ s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin m) by simpa using hm)
  refine ⟨fun j => (Function.partialInv e j).map Subtype.val, fun a => ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact x.property
  · intro ha
    let x : s := ⟨a, ha⟩
    exact ⟨e x, Option.map_eq_some_iff.mpr ⟨x, Function.partialInv_left e.injective x, rfl⟩⟩

/-- Representatives and a single sparse labeled boundary set determine the entire tuple. -/
theorem eq_of_labeledBoundary_eq {R T : Fin k → Finset V} (hR : R ∈ regionTuples K k)
    (hT : T ∈ regionTuples K k) {r : Fin k → V} (hr : ∀ i, r i ∈ R i) (ht : ∀ i, r i ∈ T i)
    (he : labeledBoundary K R = labeledBoundary K T) : R = T := by
  funext i
  apply eq_of_boundary_eq ((mem_regionTuples.mp hR).1 i) ((mem_regionTuples.mp hT).1 i)
    (hr i) (ht i)
  ext e
  rw [← mem_labeledBoundary, ← mem_labeledBoundary, he]

/-- One vertex per region and `2*k+c` optional labeled boundary slots suffice. -/
theorem card_regionTuples_le (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (k : ℕ) :
    (regionTuples K k).card ≤
      Fintype.card V ^ k * (1 + k * Fintype.card V * Fintype.card V) ^ (2 * k + c) := by
  choose rep hrep using fun R : regionTuples K k => exists_reps R.property
  choose slots hslots using fun R : regionTuples K k =>
    exists_slots (m := 2 * k + c) (labeledBoundary K R.val)
      ((card_labeledBoundary_le hK hc hl R.property).trans (Nat.sub_le _ _))
  let encode (R : regionTuples K k) := (rep R, slots R)
  have hinj : Function.Injective encode := by
    intro R T h
    obtain ⟨hr, hs⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply eq_of_labeledBoundary_eq R.property T.property (hrep R) (hr.symm ▸ hrep T)
    ext e
    rw [← hslots R, ← hslots T, hs]
  have h := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, mul_assoc, add_comm _ 1] using h

/-- For `n ≥ 2`, a nonempty family forces `k ≤ n`, so each slot has at most `n^4`
values and `k + 4*(2*k+c) ≤ 18*c`. For `n = 1`, every nonempty region is forced. -/
theorem card_regionTuples_le_pow (hK : K.IsTree) (hc : 2 ≤ c)
    (hl : (univ.filter fun v => K.degree v = 1).card ≤ c) (hk : k ≤ c + 1) :
    (regionTuples K k).card ≤ Fintype.card V ^ (18 * c) := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr hK.connected.nonempty
  by_cases h : 1 < n
  · rcases (regionTuples K k).eq_empty_or_nonempty with he | ⟨R, hR⟩
    · simp [he]
    have hb : 1 + k * n * n ≤ n ^ 4 := by
      have hkn := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (ports_le_vertices hR))
      change k * n * n ≤ n * n * n at hkn
      rw [show n * n * n = n ^ 3 by simp [pow_succ]] at hkn
      have := Nat.pow_lt_pow_right h (show 3 < 4 by decide)
      omega
    calc
      _ ≤ n ^ k * (1 + k * n * n) ^ (2 * k + c) := card_regionTuples_le hK hc hl k
      _ ≤ n ^ k * (n ^ 4) ^ (2 * k + c) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ ≤ n ^ (18 * c) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right hn (by omega)
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_not_gt h)
    have hu (R : Fin k → Finset V) (hR : R ∈ regionTuples K k) (i : Fin k) : R i = univ :=
      (nonempty_coe_sort.mp ((mem_regionTuples.mp hR).1 i).nonempty).eq_univ
    have he : Fintype.card V = 1 := show n = 1 by omega
    rw [he, one_pow, Finset.card_le_one]
    intro R hR T hT
    exact funext fun i => (hu R hR i).trans (hu T hT i).symm

/-- At one structural state, encode each exact argument by its core tuple and
one pendant subset product per port. `core` includes the entering edge factors. -/
theorem card_memo_le_pow {ι : Type*} [Fintype ι] {tuples : Finset (Fin k → ℚ)}
    {cores : Finset (Fin k → Finset V)} {core : (Fin k → Finset V) → Fin k → ℚ} {q : ι → ℚ}
    (hK : K.IsTree) (hc : 2 ≤ c) (hl : (univ.filter fun v => K.degree v = 1).card ≤ c)
    (hk : k ≤ c + 1) (hC : cores ⊆ regionTuples K k)
    (h : Products.HasScaleEncoding tuples cores core q) :
    tuples.card ≤ Fintype.card V ^ (18 * c) * (Products.subsetProducts q).card ^ (c + 1) :=
  Products.card_memo_le h ((card_le_card hC).trans (card_regionTuples_le_pow hK hc hl hk)) hk

end JoinOrder.TreeClsMT.Core

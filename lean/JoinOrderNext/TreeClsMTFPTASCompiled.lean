import JoinOrderNext.TreeClsMTMeasure
import JoinOrderNext.TreeClsMTFPTAS
import Mathlib.Data.Set.Finite.Lattice

/-!
# The finite family of arithmetic trees produced by the grammar

`Compiled` decorates the five grammar choices with their concrete port programs.
It distinguishes genuine output trees from arbitrary functions agreeing in exact cost.
-/

namespace JoinOrder.TreeClsMT.FPTAS

open Finset JoinTree

variable {V : Type*} [DecidableEq V] {G : Rooted V} {s : State V} {ord : V → ℕ}
  {d : Data V} {t : JoinTree V} {D : Deriv V}

def ports (s : State V) : Finset V := insert s.t s.J

/-- The state multiplier outside its ports; the terminal and dummy factors are inputs. -/
def factor (d : Data V) (s : State V) : ℚ := ∏ j ∈ s.S.erase s.t \ s.J, d.q j

def charge (d : Data V) (s : State V) : List (Monomial V) :=
  [⟨factor d s, ports s⟩]

def tailNode (d : Data V) (s : State V) (A : Deriv V) : Deriv V :=
  .fork (ports s) (charge d s) copy copy A (.leaf (ports s) [])

def collapseNode (G : Rooted V) (d : Data V) (s : State V) (i : V) (X Z : Deriv V) : Deriv V :=
  .fork (ports s) [] (replace i (d.b i) ∅)
    (replace i (d.q i * factor d (s.cx G i)) (s.cx G i).J) X Z

/-- The subtrees are indexed X,Z as in `Generates`, but execution order is Z,X. -/
def postponeNode (G : Rooted V) (d : Data V) (s : State V) (i : V) (X Z : Deriv V) : Deriv V :=
  .fork (ports s) [] copy (replace (G.par i) (factor d (s.pz G i)) (ports (s.pz G i))) Z X

/-- A plan and the arithmetic derivation compiled from the same structural choices. -/
inductive Compiled (G : Rooted V) (ord : V → ℕ) (d : Data V) :
    State V → JoinTree V → Deriv V → Prop where
  | done {s : State V} (hs : s.Proper G) (he : s.S = {s.t}) :
      Compiled G ord d s (.leaf s.t) (.leaf (ports s) [])
  | dummy {s : State V} (hs : s.Proper G) (i : V) (hi : i ∈ s.J) (hp : G.par i = s.t)
      (he : s.S = {s.t,i}) :
      Compiled G ord d s (.join (.leaf s.t) (.leaf i)) (.leaf (ports s) (charge d s))
  | tail {s : State V} (hs : s.Proper G) (i : V) (hi : i ∈ s.L G)
      (hp : G.par i ∈ s.S.erase i) (ho : ∀ j ∈ s.L G, ord j ≤ ord i)
      {x : JoinTree V} {A : Deriv V} (hx : Compiled G ord d (s.tail i) x A) :
      Compiled G ord d s (.join x (.leaf i)) (tailNode d s A)
  | collapse {s : State V} (hs : s.Proper G) (i : V) (hi : s.Entrance G i) (hr : i ∉ s.J)
      {x z : JoinTree V} {X Z : Deriv V}
      (hx : Compiled G ord d (s.cx G i) x X) (hz : Compiled G ord d (s.cz G i) z Z) :
      Compiled G ord d s (graft i x z) (collapseNode G d s i X Z)
  | postpone {s : State V} (hs : s.Proper G) (i : V) (hi : s.Entrance G i) (ho : s.Other G i)
      {x z : JoinTree V} {X Z : Deriv V}
      (hx : Compiled G ord d (s.px G i) x X) (hz : Compiled G ord d (s.pz G i) z Z) :
      Compiled G ord d s (graft (G.par i) z x) (postponeNode G d s i X Z)

theorem Compiled.generates (h : Compiled G ord d s t D) : Generates G ord s t := by
  induction h with
  | done hs he => exact .done hs he
  | dummy hs i hi hp he => exact .dummy hs i hi hp he
  | tail hs i hi hp ho _ ih => exact .tail hs i hi hp ho ih
  | collapse hs i hi hr _ _ ihx ihz => exact .collapse hs i hi hr ihx ihz
  | postpone hs i hi ho _ _ ihx ihz => exact .postpone hs i hi ho ihx ihz

theorem compile (d : Data V) (h : Generates G ord s t) : ∃ D, Compiled G ord d s t D := by
  induction h with
  | done hs he => exact ⟨_, .done hs he⟩
  | dummy hs i hi hp he => exact ⟨_, .dummy hs i hi hp he⟩
  | tail hs i hi hp ho _ ih =>
    obtain ⟨_, ha⟩ := ih
    exact ⟨_, .tail hs i hi hp ho ha⟩
  | collapse hs i hi hr _ _ ihx ihz =>
    obtain ⟨_, hx⟩ := ihx
    obtain ⟨_, hz⟩ := ihz
    exact ⟨_, .collapse hs i hi hr hx hz⟩
  | postpone hs i hi ho _ _ ihx ihz =>
    obtain ⟨_, hx⟩ := ihx
    obtain ⟨_, hz⟩ := ihz
    exact ⟨_, .postpone hs i hi ho hx hz⟩

/-- There are only finitely many candidate arithmetic trees. We take images over
strictly smaller states only, so no finiteness of arbitrary port programs is needed. -/
theorem Compiled.finite [Fintype V] (G : Rooted V) (ord : V → ℕ) (d : Data V) (s : State V) :
    {D | ∃ t, Compiled G ord d s t D}.Finite := by
  induction s using (measure fun s : State V => s.μ G).wf.induction with
  | h s ih =>
    let smaller (a : State V) := {D | a.μ G < s.μ G ∧ ∃ t, Compiled G ord d a t D}
    have fin (a : State V) : (smaller a).Finite := by
      by_cases h : a.μ G < s.μ G
      · exact (ih a h).subset fun _ hD => hD.2
      · simp [smaller, h]
    have bases : ({.leaf (ports s) [], .leaf (ports s) (charge d s)} : Set (Deriv V)).Finite :=
      (Set.finite_singleton _).insert _
    have tails : (⋃ i, tailNode d s '' smaller (s.tail i)).Finite :=
      Set.finite_iUnion fun i => (fin (s.tail i)).image _
    have collapses : (⋃ i, Set.image2 (collapseNode G d s i)
        (smaller (s.cx G i)) (smaller (s.cz G i))).Finite :=
      Set.finite_iUnion fun i => Set.Finite.image2 _ (fin _) (fin _)
    have postpones : (⋃ i, Set.image2 (postponeNode G d s i)
        (smaller (s.px G i)) (smaller (s.pz G i))).Finite :=
      Set.finite_iUnion fun i => Set.Finite.image2 _ (fin _) (fin _)
    apply (bases.union (tails.union (collapses.union postpones))).subset
    rintro _ ⟨_, h⟩
    cases h with
    | done => exact .inl (Set.mem_insert _ _)
    | dummy => exact .inl (Set.mem_insert_of_mem _ rfl)
    | tail hs i hi _ _ hx =>
      exact .inr (.inl (Set.mem_iUnion.mpr ⟨i, _, ⟨hs.lt_tail hi, _, hx⟩, rfl⟩))
    | collapse hs i hi hr hx hz =>
      exact .inr (.inr (.inl (Set.mem_iUnion.mpr
        ⟨i, _, ⟨hs.lt_cx hi hr, _, hx⟩, _, ⟨hs.lt_cz hi hr, _, hz⟩, rfl⟩)))
    | postpone hs i hi ho hx hz =>
      exact .inr (.inr (.inr (Set.mem_iUnion.mpr
        ⟨i, _, ⟨hs.lt_px hi ho, _, hx⟩, _, ⟨hs.lt_pz hi, _, hz⟩, rfl⟩)))

end JoinOrder.TreeClsMT.FPTAS

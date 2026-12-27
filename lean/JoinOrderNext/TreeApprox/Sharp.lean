import JoinOrderNext.TreeApprox.Greedy

/-! # Sharpness of the local loss estimate

On the four-vertex path the minimax split costs eight; peeling the endpoints
costs seven. No choice of valid restrictions can witness a larger local loss.
This is not a tight example for the global approximation ratio. -/

namespace JoinOrder.TreeApprox.Sharp

open QueryGraph JoinTree AlgebraComplete Finset TreeCuts

def base (i : Fin 4) : ℚ := if i = 0 ∨ i = 3 then 2 else 1

def path : Problem (Fin 4) :=
  ⟨fun i j => i.val + 1 = j.val, fun S => ∏ i ∈ S, base i⟩

def data : Factors path where
  base := base
  edge := fun _ => 1
  floor := 0
  base_nn := by intro i; unfold base; split <;> norm_num
  edge_nn := by intros; norm_num
  floor_nn := by norm_num
  formula := by
    intro A
    have hn : 0 ≤ ∏ i ∈ A, base i := prod_nonneg fun i _ => by unfold base; split <;> norm_num
    simpa [path] using (max_eq_right hn).symm

theorem tree : (queryGraph path).IsTree := by
  have he : queryGraph path = SimpleGraph.pathGraph 4 := by
    ext x y
    rw [SimpleGraph.pathGraph_adj]
    change x ≠ y ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val) ↔ _
    omega
  rw [he]
  exact SimpleGraph.isTree_pathGraph.mpr (by decide)

theorem expanding : Expanding data := by
  refine ⟨tree.isAcyclic, rfl, ?_, ?_, ?_⟩
  · intro i; change 0 < base i; unfold base; split <;> norm_num
  · intro e _; exact one_pos
  · intro i j _; change 1 ≤ base j * 1; unfold base; split <;> norm_num

def left : JoinTree (Fin 4) := .join (.leaf 0) (.leaf 1)
def right : JoinTree (Fin 4) := .join (.leaf 2) (.leaf 3)
def peel : JoinTree (Fin 4) := .join (.leaf 0) (.join (.join (.leaf 1) (.leaf 2)) (.leaf 3))

private theorem bestOf {A B : Finset (Fin 4)} (le : key path A ≤ key path B)
    (h : ∀ L R, L ∪ R = A ∪ B → Disjoint L R → L.Nonempty → R.Nonempty →
      key path B ≤ max (key path L) (key path R)) : Best path A B := by
  refine ⟨le, ?_⟩
  rintro L R ⟨he, hd, ⟨x, hx, y, hy, _⟩, _⟩
  exact h L R he hd ⟨_, hx⟩ ⟨_, hy⟩

private theorem single (i j : Fin 4) (h : i.val + 1 = j.val) : Cut path {i} {j} i j :=
  ⟨⟨.leaf _, rfl, by simp, trivial⟩, ⟨.leaf _, rfl, by simp, trivial⟩,
    by simpa using (show i ≠ j by omega), by simp, by simp, .inl h⟩

private theorem mid : Cut path {0,1} {2,3} 1 2 := by
  have a := (single 0 1 rfl).whole
  have b := (single 2 3 rfl).whole
  rw [singleton_union] at a b
  exact ⟨a, b, by decide, by decide, by decide, .inl rfl⟩

theorem middle_best : Best path {0,1} {2,3} := bestOf (by decide +kernel) (by decide +kernel)

/-- The order inside the first pair is reversed to put the smaller key first. -/
def greedy : JoinTree (Fin 4) := .join (.join (.leaf 1) (.leaf 0)) right

theorem minimax : Greedy path univ greedy := by
  have l := Greedy.join (single 0 1 rfl).symm (bestOf (by decide +kernel) (by decide +kernel))
    (.leaf _) (.leaf _)
  have r := Greedy.join (single 2 3 rfl) (bestOf (by decide +kernel) (by decide +kernel))
    (.leaf _) (.leaf _)
  rw [union_comm, singleton_union] at l
  rw [singleton_union] at r
  have gr := Greedy.join mid middle_best l r
  rwa [show ({0,1} : Finset (Fin 4)) ∪ {2,3} = univ by decide] at gr

theorem valid : IsValidPlan path peel := by
  refine ⟨⟨by decide, by decide⟩, ⟨⟨0, by decide, 1, by decide, .inl rfl⟩, trivial,
    ⟨⟨2, by decide, 3, by decide, .inl rfl⟩,
      ⟨⟨1, by decide, 2, by decide, .inl rfl⟩, trivial, trivial⟩, trivial⟩⟩⟩

/-- A 16-state lower certificate; we check even disconnected splits. -/
private def price (S : Finset (Fin 4)) : ℚ :=
  if S.card < 2 then 0 else if S.card = 4 then 7 else path.card S + (S.card - 2 : ℕ)

private theorem step : ∀ L R : Finset (Fin 4), Disjoint L R → L.Nonempty → R.Nonempty →
    price (L ∪ R) ≤ path.card (L ∪ R) + price L + price R := by decide +kernel

private theorem lower {S : Finset (Fin 4)} {t : JoinTree (Fin 4)} (ht : On path S t) :
    price S ≤ COut path t := by
  induction t generalizing S with
  | leaf a => simp [← ht.1, price]
  | join l r ihl ihr =>
    obtain ⟨hl, hr, rfl, hd, _⟩ := joinChildren ht
    rw [COut_join]
    exact (step _ _ hd (leafSet_nonempty _) (leafSet_nonempty _)).trans
      (add_le_add (add_le_add le_rfl (ihl hl)) (ihr hr))

theorem z07 : COut path greedy = 8 ∧ COut path peel = 7 ∧ IsOptimalPlan path peel ∧
    path.card univ = 4 ∧ On path {0,1} left ∧ On path {2,3} right ∧
    4 * (COut path peel - COut path left - COut path right) = 3 * path.card univ ∧
    ∀ l r, On path {0,1} l → On path {2,3} r →
      4 * (COut path peel - COut path l - COut path r) ≤ 3 * path.card univ := by
  have hp : COut path peel = 7 := by decide +kernel
  have hc : path.card univ = 4 := by decide +kernel
  refine ⟨by decide +kernel, hp, ⟨valid, ?_⟩, hc, ?_, ?_, by decide +kernel, ?_⟩
  · intro t ht
    exact le_trans (by decide +kernel : COut path peel ≤ price univ) (lower (on_univ_iff_valid.mpr ht))
  · exact ⟨by decide, by decide, ⟨⟨0, by decide, 1, by decide, .inl rfl⟩, trivial, trivial⟩⟩
  · exact ⟨by decide, by decide, ⟨⟨2, by decide, 3, by decide, .inl rfl⟩, trivial, trivial⟩⟩
  · intro l r hl hr
    have al : price {0,1} = 2 := by decide +kernel
    have ar : price {2,3} = 2 := by decide +kernel
    linarith [lower hl, lower hr]

end JoinOrder.TreeApprox.Sharp

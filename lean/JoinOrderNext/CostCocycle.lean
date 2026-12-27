import JoinOrderNext.CostBasic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Splitting symmetric cocycles on admissible factors

A real-valued cocycle defines an extension of the factor monoid by the additive
reals. The extension is cancellative even when the cap excludes inverses. After
group completion we can retract onto the reals by divisibility.
-/

namespace JoinOrder.CostEquivalence
noncomputable section
namespace Normalization

variable {cap : Bool}

private theorem retract_real {M : Type} [AddCancelCommMonoid M]
    (j : ℝ →+ M) (hj : Function.Injective j) : ∃ r : M →+ ℝ, ∀ x, r (j x) = x := by
  let i := Algebra.GrothendieckAddGroup.of (M := M)
  have hi : Function.Injective i := Algebra.GrothendieckAddGroup.of_injective
  let := (Module.Baer.of_divisible ℝ).injective
  obtain ⟨r, hr⟩ := Module.Injective.out (i.comp j).toIntLinearMap (hi.comp hj)
    (LinearMap.id : ℝ →ₗ[ℤ] ℝ)
  exact ⟨r.toAddMonoidHom.comp i, hr⟩

private structure Twist (cap : Bool) where
  f : ℚ
  valid : Factor cap f
  r : ℝ

private theorem Twist.eq {x y : Twist cap} (hf : x.f = y.f) (hr : x.r = y.r) : x = y := by
  cases x; cases y; simp_all

/-- A symmetric normalized cocycle is a coboundary, with or without the factor cap. -/
theorem split_cocycle (d : ℚ → ℚ → ℝ)
    (h1 : ∀ {f}, Factor cap f → d 1 f = 0)
    (hs : ∀ {f g}, Factor cap f → Factor cap g → d f g = d g f)
    (ha : ∀ {f g k}, Factor cap f → Factor cap g → Factor cap k →
      d f g + d (f*g) k = d g k + d f (g*k)) :
    ∃ E : ℚ → ℝ, E 1 = 0 ∧ ∀ {f g}, Factor cap f → Factor cap g →
      E (f*g) = E f + E g + d f g := by
  classical
  -- The minus sign makes the retraction on (f,0) give E(f) directly.
  let unit : Twist cap := ⟨1, Factor.one, 0⟩
  let combine (x y : Twist cap) : Twist cap :=
    ⟨x.f * y.f, Factor.mul x.valid y.valid, x.r + y.r - d x.f y.f⟩
  let : AddCancelCommMonoid (Twist cap) := {
    zero := unit
    add := combine
    nsmul := @nsmulRec _ ⟨unit⟩ ⟨combine⟩
    zero_add := fun x => Twist.eq (one_mul _) (by
      change 0 + x.r - d 1 x.f = x.r
      rw [zero_add, h1 x.valid, sub_zero])
    add_zero := fun x => Twist.eq (mul_one _) (by
      change x.r + 0 - d x.f 1 = x.r
      rw [add_zero, hs x.valid Factor.one, h1 x.valid, sub_zero])
    add_comm := fun x y => Twist.eq (mul_comm _ _) (by
      change x.r + y.r - d x.f y.f = y.r + x.r - d y.f x.f
      rw [add_comm, hs x.valid y.valid])
    add_assoc := fun x y z => Twist.eq (mul_assoc _ _ _) (by
      change (combine (combine x y) z).r = (combine x (combine y z)).r
      dsimp [combine]
      linear_combination -ha x.valid y.valid z.valid)
    add_left_cancel := by
      intro x y z h
      have hf : y.f = z.f := mul_left_cancel₀ x.valid.1.ne' (congrArg Twist.f h)
      apply Twist.eq hf
      have hr : (combine x y).r = (combine x z).r := congrArg Twist.r h
      dsimp [combine] at hr
      rw [hf] at hr
      exact add_left_cancel (sub_left_inj.mp hr) }
  let j : ℝ →+ Twist cap := {
    toFun := fun t => ⟨1, Factor.one, t⟩
    map_zero' := rfl
    map_add' := fun a b => Twist.eq (one_mul 1).symm (by
      change a + b = a + b - d 1 1
      rw [h1 Factor.one, sub_zero]) }
  obtain ⟨r, hr⟩ := retract_real j (fun _ _ h => congrArg Twist.r h)
  refine ⟨fun f => if hf : Factor cap f then r ⟨f, hf, 0⟩ else 0, ?_, ?_⟩
  · simp only [dite_eq_left (Factor.one (cap := cap))]
    exact map_zero r
  intro f g hf hg
  simp only [dite_eq_left (Factor.mul hf hg), dite_eq_left hf, dite_eq_left hg]
  have h : (⟨f, hf, 0⟩ + ⟨g, hg, 0⟩ : Twist cap) + j (d f g) = ⟨f*g, Factor.mul hf hg, 0⟩ := by
    apply Twist.eq (mul_one _)
    change 0 + 0 - d f g + d f g - d (f*g) 1 = 0
    rw [hs (Factor.mul hf hg) Factor.one, h1 (Factor.mul hf hg)]
    ring
  have he := congrArg r h
  rw [map_add, map_add, hr] at he
  exact he.symm

end Normalization
end
end JoinOrder.CostEquivalence

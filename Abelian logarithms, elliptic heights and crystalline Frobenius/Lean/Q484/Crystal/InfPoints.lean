import Mathlib

namespace Q484.Crystal

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k]
    (E : WeierstrassCurve.Affine k) [E.IsElliptic]

/-- Every abscissa occurs on the smooth affine chart, in any characteristic. -/
theorem affine_exists_y (x : k) : ∃ y : k, E.Nonsingular x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (C (1 : k) * X ^ 2 + C (E.a₁ * x + E.a₃) * X +
      C (-(x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  refine ⟨y, E.equation_iff_nonsingular.mp ?_⟩
  rw [E.equation_iff]
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hy
  linear_combination hy

/-- Applies to the false coordinate of affineCoords by reflexivity. -/
theorem affine_abscissa_surjective (coord : E.Point → k)
    (hcoord : ∀ x y h, coord (.some x y h) = x) : Function.Surjective coord := by
  intro x
  obtain ⟨y, hy⟩ := affine_exists_y E x
  exact ⟨.some x y hy, hcoord x y hy⟩

theorem infinite_affine_points [Infinite k] : Infinite E.Point := by
  let coord : E.Point → k
    | .zero => 0
    | .some x _ _ => x
  exact Infinite.of_surjective coord (affine_abscissa_surjective E coord (by intros; rfl))

end Q484.Crystal

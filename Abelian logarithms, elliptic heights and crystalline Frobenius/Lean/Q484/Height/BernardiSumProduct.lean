import Mathlib

namespace Q484.Height

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

private theorem chord_product_elim (A B C y v : K) :
    (A - (2*y*v+B*y+C*v)) * (A+B*C+(2*y*v+B*y+C*v)) =
    A*(A+B*C) - 4*(y^2+C*y)*(v^2+B*v) - B^2*(y^2+C*y) - C^2*(v^2+B*v) := by
  ring

variable [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x y u v : K} (hx : W.Equation x y) (hu : W.Equation u v) (hne : x ≠ u)

include hx hu hne

theorem bernardi_addX_sum :
    W.addX x u (W.slope x u y v) + W.addX x u (W.slope x u y (W.negY u v)) =
    (2*x*u*(x+u) + W.b₂*x*u + W.b₄*(x+u) + W.b₆)/(x-u)^2 := by
  rw [W.equation_iff] at hx hu
  simp only [slope_of_X_ne hne, addX, negY, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have h := sub_ne_zero.mpr hne
  field_simp
  linear_combination 2*hx + 2*hu

/- The product identity uses no division by two, including in the
elimination of the two ordinates. -/
theorem bernardi_addX_product :
    W.addX x u (W.slope x u y v) * W.addX x u (W.slope x u y (W.negY u v)) =
    (x^2*u^2 - W.b₄*x*u - W.b₆*(x+u) - W.b₈)/(x-u)^2 := by
  rw [W.equation_iff] at hx hu
  have h := sub_ne_zero.mpr hne
  let A := x*u*(x+u) + 2*W.a₂*x*u + W.a₄*(x+u) + 2*W.a₆
  let B := W.a₁*u + W.a₃
  let C := W.a₁*x + W.a₃
  have hp : W.addX x u (W.slope x u y v) * (x-u)^2 =
      A - (2*y*v+B*y+C*v) := by
    rw [slope_of_X_ne hne, addX]
    dsimp [A, B, C]
    field_simp
    linear_combination hx + hu
  have hm : W.addX x u (W.slope x u y (W.negY u v)) * (x-u)^2 =
      A+B*C+(2*y*v+B*y+C*v) := by
    rw [slope_of_X_ne hne, addX, negY]
    dsimp [A, B, C]
    field_simp
    linear_combination hx + hu
  have hy : y^2+C*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
    dsimp [C]
    linear_combination hx
  have hv : v^2+B*v = u^3 + W.a₂*u^2 + W.a₄*u + W.a₆ := by
    dsimp [B]
    linear_combination hu
  apply (eq_div_iff (pow_ne_zero 2 h)).mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [mul_assoc _ ((x-u)^2), mul_mul_mul_comm _ _ ((x-u)^2) ((x-u)^2)]
  rw [hp, hm, chord_product_elim, hy, hv]
  dsimp [A, B, C, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end Q484.Height

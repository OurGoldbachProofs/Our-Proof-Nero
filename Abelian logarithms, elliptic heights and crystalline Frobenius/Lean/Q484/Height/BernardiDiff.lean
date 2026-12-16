import Mathlib

namespace Q484.Height

variable {K : Type*} [Field K]

/- §6.4, lines 2335–2342. For the invariant parameter z, d and D are
the first and second derivatives of x(z). The two chord slopes use
(u,v) and its inverse (u,-v-a₁u-a₃), respectively. -/
theorem bernardi_log_second (a₁ a₂ a₃ a₄ a₆ x y u v d D Xp Xm : K)
    (hx : y^2 + a₁*x*y + a₃*y = x^3 + a₂*x^2 + a₄*x + a₆)
    (hu : v^2 + a₁*u*v + a₃*v = u^3 + a₂*u^2 + a₄*u + a₆)
    (hne : x ≠ u)
    (hd : d = 2*y + a₁*x + a₃)
    (hD : D = 6*x^2 + (a₁^2 + 4*a₂)*x + a₁*a₃ + 2*a₄)
    (hp : Xp = ((y-v)/(x-u))^2 + a₁*((y-v)/(x-u)) - a₂ - x - u)
    (hm : Xm = ((y+v+a₁*u+a₃)/(x-u))^2 + a₁*((y+v+a₁*u+a₃)/(x-u)) - a₂ - x - u) :
    D/(x-u) - (d/(x-u))^2 = -Xp - Xm + 2*x := by
  rw [hd, hD, hp, hm]
  have h : x-u ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  linear_combination 2*hu - 2*hx

open WeierstrassCurve.Affine

theorem bernardi_log_second_addX [DecidableEq K] (W : WeierstrassCurve.Affine K)
    {x y u v : K} (hx : W.Equation x y) (hu : W.Equation u v) (hne : x ≠ u) :
    (6*x^2 + (W.a₁^2 + 4*W.a₂)*x + W.a₁*W.a₃ + 2*W.a₄)/(x-u) -
      ((2*y + W.a₁*x + W.a₃)/(x-u))^2 =
    -W.addX x u (W.slope x u y v) - W.addX x u (W.slope x u y (W.negY u v)) + 2*x := by
  refine bernardi_log_second W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ x y u v _ _ _ _
    ((W.equation_iff x y).mp hx) ((W.equation_iff u v).mp hu) hne rfl rfl ?_ ?_
  · rw [slope_of_X_ne hne, addX]
  · rw [slope_of_X_ne hne, addX, negY,
      show y - (-v - W.a₁*u - W.a₃) = y+v+W.a₁*u+W.a₃ by ring]

end Q484.Height

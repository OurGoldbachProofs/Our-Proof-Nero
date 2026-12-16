import Mathlib

namespace Q484.Crystal

variable {K : Type*} [CommRing K]

theorem trace_slope_ball_div [IsDomain K] (a b l c x y : K) (hne : x ≠ y)
    (hx : c^2 * (x^3 + a*x + b) = (1-l*x)^2)
    (hy : c^2 * (y^3 + a*y + b) = (1-l*y)^2) :
    c^2 * (x^2 + x*y + y^2 + a) = l^2 * (x+y) - 2*l := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx - hy

theorem trace_slope_ball_roots (a b l c x y t : K)
    (h₁ : c^2 * (x+y+t) = l^2)
    (hx : c^2 * (x^3 + a*x + b) = (1-l*x)^2)
    (hdiv : c^2 * (x^2 + x*y + y^2 + a) = l^2 * (x+y) - 2*l) :
    c^2 * (x*y + x*t + y*t) = a*c^2 + 2*l ∧
      c^2 * (x*y*t) = 1 - b*c^2 := by
  have h₂ : c^2 * (x*y + x*t + y*t) = a*c^2 + 2*l := by
    linear_combination (x+y) * h₁ - hdiv
  refine ⟨h₂,?_⟩
  linear_combination hx + x * h₂ - x^2 * h₁

end Q484.Crystal

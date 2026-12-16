import Mathlib

namespace Q484.Crystal

/-- Specializing the projective chord formula at a repeated point gives
the affine tangent, including the horizontal tangent case. -/
theorem trace_slope_ball_tangent {K : Type*} [Field K] (a b x y l c : K)
    (hy : y ≠ 0) (h₂ : (2 : K) ≠ 0) (eq : y^2 = x^3 + a*x + b)
    (hl : l * (1 - a*(x/y)*(1/y+1/y) - b*((1/y)^2+1/y*(1/y)+(1/y)^2)) =
      (x/y)^2 + (x/y)*(x/y) + (x/y)^2 + a*(1/y)^2)
    (hc : c*y = 1-l*x) :
    c*(3*x^2+a) = -2*l*y ∧ c ≠ 0 ∧ c*((3*x^2+a)/(2*y)) = -l := by
  have h : l*(y^2-2*a*x-3*b) = 3*x^2+a := by
    field_simp [hy] at hl
    linear_combination hl
  have hd : y^2-2*a*x-3*b = (3*x^2+a)*x-2*y^2 := by
    linear_combination 3 * eq
  rw [hd] at h
  have ht : c*(3*x^2+a) = -2*l*y := by
    apply mul_right_cancel₀ hy
    linear_combination (3*x^2+a)*hc - h
  refine ⟨ht, ?_, ?_⟩
  · intro hz
    rw [hz,zero_mul] at ht hc
    have hn : l ≠ 0 := by
      intro h0
      rw [h0,zero_mul,sub_zero] at hc
      exact zero_ne_one hc
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₂) hn) hy ht.symm
  · rw [← mul_div_assoc,ht]
    apply (div_eq_iff (mul_ne_zero h₂ hy)).mpr
    ring

end Q484.Crystal

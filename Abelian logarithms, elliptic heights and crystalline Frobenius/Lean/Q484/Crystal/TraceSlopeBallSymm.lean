import Mathlib

namespace Q484.Crystal

private theorem trace_slope_ball_cancel {K : Type*} [Field K] (x y t X Y T : K)
    (hx : X ≠ 0) (hy : Y ≠ 0) (ht : T ≠ 0) :
    (t/T+x/X+y/Y)*(X*Y*T) = t*(X*Y)+x*(Y*T)+y*(X*T) := by
  calc
    _ = (t/T*T)*(X*Y)+(x/X*X)*(Y*T)+(y/Y*Y)*(X*T) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ ht,div_mul_cancel₀ _ hx,div_mul_cancel₀ _ hy]

theorem trace_slope_ball_symm {K : Type*} [Field K] (a b l c x y t : K)
    (hc : c ≠ 0)
    (h₁ : c^2*(x+y+t) = l^2)
    (h₂ : c^2*(x*y+x*t+y*t) = a*c^2+2*l)
    (h₃ : c^2*(x*y*t) = 1-b*c^2) :
    (1-l*x)*(1-l*y)*(1-l*t) = 1+a*l^2+b*l^3 ∧
    (1+a*l^2+b*l^3 ≠ 0 → 1-l*t ≠ 0 ∧
      c*t/(1-l*t)+c*x/(1-l*x)+c*y/(1-l*y) =
        -(2*a*l*c+3*b*l^2*c)/(1+a*l^2+b*l^3)) := by
  have hp : (1-l*x)*(1-l*y)*(1-l*t) = 1+a*l^2+b*l^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination -l*h₁ + l^2*h₂ - l^3*h₃
  refine ⟨hp,fun h => ?_⟩
  have hn : (1-l*x)*(1-l*y)*(1-l*t) ≠ 0 := by rwa [hp]
  obtain ⟨hxy,ht⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  refine ⟨ht,(eq_div_iff h).mpr ?_⟩
  rw [← hp,trace_slope_ball_cancel _ _ _ _ _ _ hx hy ht]
  apply mul_left_cancel₀ hc
  linear_combination h₁ - 2*l*h₂ + 3*l^2*h₃

end Q484.Crystal


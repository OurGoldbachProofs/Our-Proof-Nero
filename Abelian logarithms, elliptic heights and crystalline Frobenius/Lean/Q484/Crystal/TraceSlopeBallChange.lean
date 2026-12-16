import Mathlib

namespace Q484.Crystal
variable {K : Type*} [Field K]

theorem trace_ball_incidence (x y l c : K) (hy : y ≠ 0) (h : 1/y-l*(x/y) = c) :
    c*y = 1-l*x := by
  rw [← h,sub_mul,mul_assoc,div_mul_cancel₀ _ hy,div_mul_cancel₀ _ hy]

theorem trace_ball_intercept (x y u v l c : K) (h : x ≠ u)
    (p : c*y = 1-l*x) (q : c*v = 1-l*u) : c ≠ 0 := by
  intro e
  rw [e,zero_mul,eq_comm,sub_eq_zero] at p q
  have hne : l ≠ 0 := by intro z; rw [z,zero_mul] at p; exact one_ne_zero p
  exact h (mul_left_cancel₀ hne (p.symm.trans q))

theorem trace_ball_double_div (a l c x y : K)
    (p : c*y = 1-l*x) (tan : c*(3*x^2+a) = -2*l*y) :
    c^2*(x^2+x*x+x^2+a) = l^2*(x+x)-2*l := by
  linear_combination c * tan - 2*l*p

theorem trace_ball_cubic (a b l c x y : K) (p : c*y = 1-l*x)
    (eq : y^2 = x^3+a*x+b) :
    c^2*(x^3+a*x+b) = (1-l*x)^2 := by
  rw [← eq,← mul_pow,p]

theorem trace_ball_return (x y u v t w l c e : K)
    (hy : y ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (p : c*y = 1-l*x) (q : c*v = 1-l*u) (r : c*w = l*t-1)
    (ht : 1-l*t ≠ 0)
    (h : c*t/(1-l*t)+c*x/(1-l*x)+c*u/(1-l*u) = -e) :
    w ≠ 0 ∧ t/w = x/y+u/v+e ∧ 1/w = l*(x/y+u/v+e)-c := by
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,mul_zero] at r
    exact ht (sub_eq_zero.mpr (sub_eq_zero.mp r.symm).symm)
  have e₁ : 1-l*t = -(c*w) := by rw [r,neg_sub]
  rw [← p,← q,e₁,div_neg,mul_div_mul_left _ _ hc,
    mul_div_mul_left _ _ hc,mul_div_mul_left _ _ hc] at h
  have out : t/w = x/y+u/v+e := by linear_combination -h
  refine ⟨hw,out,?_⟩
  rw [← out]
  field_simp
  linear_combination r

end Q484.Crystal

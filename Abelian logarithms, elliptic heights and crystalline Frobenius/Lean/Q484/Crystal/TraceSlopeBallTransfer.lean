import Q484.Crystal.TraceSlopeBallChange
import Q484.Crystal.TraceSlopeBallRoots
import Q484.Crystal.TraceSlopeBallSymm

namespace Q484.Crystal
set_option maxHeartbeats 2000000

theorem trace_slope_ball_transfer {K : Type*} [Field K] (a b x y u v t w l c : K)
    (hy : y ≠ 0) (hv : v ≠ 0)
    (eqx : y^2 = x^3+a*x+b) (equ : v^2 = u^3+a*u+b)
    (p : c*y = 1-l*x) (q : c*v = 1-l*u)
    (tan : x = u → c*(3*x^2+a) = -2*l*y ∧ c ≠ 0)
    (sum : c^2*(x+u+t) = l^2) (image : c*w = l*t-1)
    (den : 1+a*l^2+b*l^3 ≠ 0) :
    let e := (2*a*l*c+3*b*l^2*c)/(1+a*l^2+b*l^3)
    w ≠ 0 ∧ t/w = x/y+u/v+e ∧ 1/w = l*(x/y+u/v+e)-c := by
  have hx := trace_ball_cubic a b l c x y p eqx
  have hu := trace_ball_cubic a b l c u v q equ
  have both : c ≠ 0 ∧ c^2*(x^2+x*u+u^2+a) = l^2*(x+u)-2*l := by
    by_cases h : x = u
    · obtain ⟨ht,hc⟩ := tan h
      subst u
      exact ⟨hc,trace_ball_double_div a l c x y p ht⟩
    · exact ⟨trace_ball_intercept x y u v l c h p q,trace_slope_ball_div a b l c x u h hx hu⟩
  obtain ⟨h₂,h₃⟩ := trace_slope_ball_roots a b l c x u t sum hx both.2
  obtain ⟨ht,h⟩ := (trace_slope_ball_symm a b l c x u t both.1 sum h₂ h₃).2 den
  rw [neg_div] at h
  exact trace_ball_return x y u v t w l c _ hy hv both.1 p q image ht h

end Q484.Crystal

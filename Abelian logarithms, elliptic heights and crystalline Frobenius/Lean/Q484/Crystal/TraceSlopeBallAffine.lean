import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {K : Type*} [Field K]

theorem trace_slope_ball_ne (W : WeierstrassCurve.Affine K) (x y u v : K)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (ht : x = u → y = v ∧ 2*y ≠ 0) :
    ¬ (x = u ∧ y = W.negY u v) := by
  rintro ⟨hx,hy⟩
  obtain ⟨hv,hn⟩ := ht hx
  apply hn
  rw [negY,h1,h3,zero_mul,sub_zero,sub_zero,← hv] at hy
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp hy

theorem trace_slope_ball_affine [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (x y u v l c : K) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hy : c*y = 1-l*x) (hv : c*v = 1-l*u)
    (ht : x = u → y = v ∧ c*((3*x^2+W.a₄)/(2*y)) = -l ∧ 2*y ≠ 0) :
    c * W.slope x u y v = -l ∧
    c^2 * (x + u + W.addX x u (W.slope x u y v)) = l^2 ∧
    c * W.addY x u y (W.slope x u y v) = l * W.addX x u (W.slope x u y v) - 1 := by
  have hs : c * W.slope x u y v = -l := by
    by_cases hx : x = u
    · have hn := trace_slope_ball_ne W x y u v h1 h3 fun h => ⟨(ht h).1,(ht h).2.2⟩
      have hne : y ≠ W.negY u v := fun h => hn ⟨hx,h⟩
      rw [slope_of_Y_ne hx hne]
      simpa only [negY,h1,h2,h3,mul_zero,zero_mul,add_zero,sub_zero,
        sub_neg_eq_add,← two_mul] using (ht hx).2.1
    · rw [slope_of_X_ne hx,← mul_div_assoc]
      apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
      rw [mul_sub,hy,hv]
      ring
  refine ⟨hs,?_,?_⟩
  · have he : x + u + W.addX x u (W.slope x u y v) = W.slope x u y v ^ 2 := by
      rw [addX,h1,h2]
      ring
    rw [he,← mul_pow,hs,neg_sq]
  · rw [addY,negAddY,negY,h1,h3,zero_mul,sub_zero,sub_zero,mul_neg,mul_add,
      ← mul_assoc,hs,hy]
    ring

end Q484.Crystal

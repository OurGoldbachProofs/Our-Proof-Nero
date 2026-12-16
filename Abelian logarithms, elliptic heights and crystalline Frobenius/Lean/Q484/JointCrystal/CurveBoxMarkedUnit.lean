import Mathlib

namespace Q484.JointCrystal
open NormedSpace

variable {K : Type*} [NormedField K]

theorem curveBoxMarkedRatio (di dj ds σi σj σs s a b y H : K)
    (hi : di ≠ 0) (hj : dj ≠ 0) (hsum : ds ≠ 0) (hs : s ≠ 0)
    (ni : ‖di‖ = ‖σi‖) (nj : ‖dj‖ = ‖σj‖) (nsum : ‖ds‖ = ‖σs‖)
    (hy : y = s * ds / (di * dj)) (hH : H = s * σs / (σi * σj) * b)
    (hab : a * b = 1) :
    y / H = ds * σi * σj / (di * dj * σs) * a ∧
    ‖ds * σi * σj / (di * dj * σs)‖ = 1 := by
  have qi : σi ≠ 0 := norm_ne_zero_iff.mp (by rw [← ni]; exact norm_ne_zero_iff.mpr hi)
  have qj : σj ≠ 0 := norm_ne_zero_iff.mp (by rw [← nj]; exact norm_ne_zero_iff.mpr hj)
  have qs : σs ≠ 0 := norm_ne_zero_iff.mp (by rw [← nsum]; exact norm_ne_zero_iff.mpr hsum)
  have hb : b ≠ 0 := fun h => zero_ne_one ((mul_zero a).symm.trans (h ▸ hab))
  constructor
  · rw [hy,hH,div_eq_iff (mul_ne_zero (div_ne_zero (mul_ne_zero hs qs) (mul_ne_zero qi qj)) hb)]
    calc
      _ = s * ds / (di * dj) * (a*b) := by rw [hab,mul_one]
      _ = _ := by field_simp <;> ring
  · simp only [norm_div,norm_mul,ni,nj,nsum]
    rw [show ‖σs‖ * ‖σi‖ * ‖σj‖ = ‖σi‖ * ‖σj‖ * ‖σs‖ by ring]
    exact div_self (mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr qi)
      (norm_ne_zero_iff.mpr qj)) (norm_ne_zero_iff.mpr qs))

theorem curveBoxMarkedUnit [CharZero K] (di dj ds σi σj σs s tq y H : K)
    (hi : di ≠ 0) (hj : dj ≠ 0) (hsum : ds ≠ 0) (hs : s ≠ 0)
    (ni : ‖di‖ = ‖σi‖) (nj : ‖dj‖ = ‖σj‖) (nsum : ‖ds‖ = ‖σs‖)
    (hy : y = s * ds / (di * dj)) (hH : H = s * σs / (σi * σj) * exp (-tq))
    (hexp : exp tq * exp (-tq) = 1) :
    y / H = ds * σi * σj / (di * dj * σs) * exp tq ∧
    ‖ds * σi * σj / (di * dj * σs)‖ = 1 :=
  curveBoxMarkedRatio di dj ds σi σj σs s (exp tq) (exp (-tq)) y H
    hi hj hsum hs ni nj nsum hy hH hexp

end Q484.JointCrystal


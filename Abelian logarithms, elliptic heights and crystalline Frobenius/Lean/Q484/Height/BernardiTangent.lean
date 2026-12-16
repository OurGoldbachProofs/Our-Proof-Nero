import Mathlib

namespace Q484.Height
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The invariant differential and the equation determine both derivatives
without cancelling either partial derivative of the equation. -/
theorem bernardi_tangent (a₂ a₄ a₆ : K) (T W : PowerSeries K)
    (curve : W = T^3 + C a₂*T^2*W + C a₄*T*W^2 + C a₆*W^3)
    (hw : W ≠ 0)
    (diff : derivative T * W - T * derivative W = -2*W) :
    derivative T = 1 - C a₂*T^2 - 2*C a₄*T*W - 3*C a₆*W^2 ∧
    derivative W = 3*T^2 + 2*C a₂*T*W + C a₄*W^2 := by
  let D := 1 - C a₂*T^2 - 2*C a₄*T*W - 3*C a₆*W^2
  let N := 3*T^2 + 2*C a₂*T*W + C a₄*W^2
  have de : derivative W * D = derivative T * N := by
    have h := congrArg (fun f : PowerSeries K => derivative f) curve
    simp only [pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz,
      smul_eq_mul, derivative_C] at h
    unfold D N
    linear_combination h
  have det : W*D - T*N = -2*W := by
    unfold D N
    linear_combination 3*curve
  have nz : (-2 : PowerSeries K)*W ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by
      intro h
      rw [show (2 : PowerSeries K) = 1 + 1 by ring] at h
      have he := congrArg (fun f : PowerSeries K => constantCoeff f) h
      simp only [map_add, map_one, map_zero] at he
      norm_num at he)) hw
  constructor
  · change derivative T = D
    apply mul_left_cancel₀ nz
    linear_combination D*diff + T*de - derivative T*det
  · change derivative W = N
    apply mul_left_cancel₀ nz
    linear_combination N*diff + W*de - derivative W*det

end Q484.Height

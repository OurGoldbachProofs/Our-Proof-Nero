import Q484.Height.BernardiUnique

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [Field K] [CharZero K]

/-- Expand in the first parameter with the second one fixed and nonzero.
The two shifts have opposite constant terms and equal first derivatives.
The pole in the difference of x-coordinates is cleared before division. -/
theorem bernardi_addition_formal {A B G N D S T U V W Z : PowerSeries K}
    (ht : T ≠ 0) (hd : D ≠ 0)
    (ha : T * sigmaCurv A = U * A^2) (hb : T * sigmaCurv B = V * B^2)
    (hs : T * sigmaCurv S = W * S^2)
    (hn : T * sigmaCurv N = (U + V - 2 * W + Z) * N^2)
    (hden : T * sigmaCurv D = Z * D^2)
    (hg : G * D = N * S^2)
    (a : constantCoeff A ≠ 0) (b : constantCoeff B = -constantCoeff A)
    (ab : constantCoeff (derivative A) = constantCoeff (derivative B))
    (g : constantCoeff G = -(constantCoeff A)^2)
    (g' : constantCoeff (derivative G) = 0) : A * B = G := by
  have cg : constantCoeff G ≠ 0 := by rw [g]; exact neg_ne_zero.mpr (pow_ne_zero 2 a)
  have nz : G ≠ 0 := by intro e; exact cg (by rw [e,map_zero])
  let w := A * B * G⁻¹
  have eq : A * B = w * G := by
    dsimp [w]
    rw [mul_assoc,PowerSeries.inv_mul_cancel G cg,mul_one]
  have hw : constantCoeff w = 1 := by
    apply mul_right_cancel₀ cg
    rw [← map_mul,← eq,map_mul,b,g]
    ring
  have hw' : constantCoeff (derivative w) = 0 := by
    have h := congrArg (fun f : PowerSeries K => constantCoeff (derivative f)) eq
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,b,ab,g',mul_zero,add_zero] at h
    apply mul_right_cancel₀ cg
    linear_combination -h
  refine bernardi_ratio_unique ht nz eq hw hw' (sigmaCurv_cleared_mul ha hb) ?_
  have h := sigmaCurv_cleared_mul hn (sigmaCurv_cleared_pow hs 2)
  rw [← hg,sigmaCurv_mul,Nat.cast_ofNat] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  linear_combination h - G^2 * hden

end Q484.Height

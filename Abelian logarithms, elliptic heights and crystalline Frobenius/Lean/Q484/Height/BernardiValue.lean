import Q484.Height.BernardiAddition
import Q484.Signed.SigmaPointValue

namespace Q484.Height
open PowerSeries Q484.Signed

/-- Evaluate after clearing the pole. Neither the inverse of the normalized
unit nor its quotient series needs to converge at the evaluation point. -/
theorem bernardi_addition_value {K : Type*} [NormedField K] [CompleteSpace K]
    {A B G N D S : PowerSeries K} {z a b u v d x y : K}
    (ab : A * B = G) (hg : G * D = N * S^2)
    (ha : SeriesValue z A a) (hb : SeriesValue z B b) (hu : SeriesValue z S u)
    (hd : SeriesValue z D d) (hn : SeriesValue z N ((y-x)*d*v^2))
    (du : u ≠ 0) (dv : v ≠ 0) (dd : d ≠ 0) :
    a * b / (u^2 * v^2) = y - x := by
  have h := ((ha.mul hb).mul hd).unique_of_eq (hn.mul (hu.pow 2)) (by rw [ab,hg])
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 du) (pow_ne_zero 2 dv))).mpr
  apply mul_right_cancel₀ dd
  linear_combination h

end Q484.Height

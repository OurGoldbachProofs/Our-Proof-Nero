import Q484.Height.BernardiCurvValue

namespace Q484.Height
open PowerSeries Q484.Signed

/-- Substitute z=uX and q=vX in the cleared formal identity. Evaluation
at X=1 uses only the four original sigma series and the two regularized
x-series, including when the chosen place has additive reduction. -/
theorem bernardi_diagonal {K : Type*} [NormedField K] [CompleteSpace K]
    {u v a b x y plus minus offset : K} {σ P : PowerSeries K}
    (hu : u ≠ 0) (hv : v ≠ 0) (na : a ≠ 0) (nb : b ≠ 0)
    (ha : SeriesValue u σ a) (hb : SeriesValue v σ b)
    (hp : SeriesValue (u+v) σ plus) (hm : SeriesValue (u-v) σ minus)
    (hx : SeriesValue u P (u^2*(x+offset))) (hy : SeriesValue v P (v^2*(y+offset)))
    (cleared : X^2*sigmaCurv σ = -P*σ^2)
    (identity : rescale (u+v) σ * rescale (u-v) σ =
      (rescale v σ)^2 * rescale u (sigmaCurv σ) -
      (rescale u σ)^2 * rescale v (sigmaCurv σ)) :
    plus * minus / (a^2 * b^2) = y - x := by
  have h₁ := (bernardi_rescale_value hp).mul (bernardi_rescale_value hm)
  have h₂ := ((bernardi_rescale_value ha).pow 2).mul (bernardi_curv_value hv hb hy cleared)
  have h₃ := ((bernardi_rescale_value hb).pow 2).mul (bernardi_curv_value hu ha hx cleared)
  have eq := (h₁.add h₂).unique_of_eq h₃ (eq_sub_iff_add_eq.mp identity)
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 na) (pow_ne_zero 2 nb))).mpr
  linear_combination eq

end Q484.Height

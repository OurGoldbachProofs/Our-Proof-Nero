import Q484.Signed.SigmaBernardiSeries
import Q484.Signed.SigmaPointValue

namespace Q484.Height

open PowerSeries Q484.Signed

variable {K : Type*} [NormedField K] {u s x offset : K} {σ P : PowerSeries K}

theorem bernardi_rescale_value (h : SeriesValue u σ s) :
    SeriesValue 1 (rescale u σ) s := by
  unfold SeriesValue at h ⊢
  simpa only [coeff_rescale, one_pow, mul_one, one_mul, mul_comm] using h

variable [CompleteSpace K]

/- Clear the pole before taking values. Absolute convergence for the
curvature follows from cancellation of X² at a nonzero parameter. -/
theorem bernardi_curv_value (hu : u ≠ 0) (hσ : SeriesValue u σ s)
    (hx : SeriesValue u P (u^2*(x+offset)))
    (hcleared : X^2*sigmaCurv σ = -P*σ^2) :
    SeriesValue 1 (rescale u (sigmaCurv σ)) (-(x+offset)*s^2) := by
  apply bernardi_rescale_value
  apply SeriesValue.cancel_X_pow (m := 2) hu
  rw [mul_comm (sigmaCurv σ), hcleared]
  have h := ((SeriesValue.const u (-1)).mul hx).mul (hσ.pow 2)
  rw [map_neg, map_one, neg_one_mul,
    show -1 * (u^2*(x+offset)) * s^2 = -(x+offset)*s^2*u^2 by ring] at h
  exact h

theorem bernardi_curv_value_offset (hu : u ≠ 0) (hσ : SeriesValue u σ s)
    (hx : SeriesValue u P (u^2*x))
    (hcleared : X^2*sigmaCurv σ = -(P + X^2*C offset)*σ^2) :
    SeriesValue 1 (rescale u (sigmaCurv σ)) (-(x+offset)*s^2) := by
  refine bernardi_curv_value hu hσ ?_ hcleared
  rw [mul_add]
  exact hx.add ((SeriesValue.X_pow u 2).mul (SeriesValue.const u offset))

theorem bernardi_series_curv_value [CharZero K] (hu : u ≠ 0)
    (hσ : SeriesValue u (bernardiSeries P) s)
    (hx : SeriesValue u (1 + X^2*P) (u^2*(x+offset))) :
    SeriesValue 1 (rescale u (sigmaCurv (bernardiSeries P))) (-(x+offset)*s^2) :=
  bernardi_curv_value hu hσ hx (bernardi_series_curvature P)

end Q484.Height

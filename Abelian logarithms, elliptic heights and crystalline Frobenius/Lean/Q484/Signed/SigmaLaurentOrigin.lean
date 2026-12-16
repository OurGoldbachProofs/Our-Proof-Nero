import Q484.Signed.SigmaLaurentLong
import Q484.Signed.SigmaAnalyticChart

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem sigma_laurent_origin (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v) :
    ∃ x y : LaurentSeries K, x.order = -2 ∧ y.order = -3 ∧
      (y^2 + algebraMap K (LaurentSeries K) E.a₁*x*y + algebraMap K (LaurentSeries K) E.a₃*y =
       x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 + algebraMap K (LaurentSeries K) E.a₄*x +
       algebraMap K (LaurentSeries K) E.a₆) ∧
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v) ∧
      -x/y = algebraMap (PowerSeries K) (LaurentSeries K) d.t := by
  have ht : coeff 1 d.t = 1 := by
    have h := congrArg constantCoeff d.tangent
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h
    simpa [d.zero_t, d.zero_w] using h
  obtain ⟨u,hw,hu⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w ht d.equation
  obtain ⟨ox,oy,eq,hz,nw⟩ := sigma_laurent_chart E d.t d.w u d.zero_t ht hw hu
    (by simpa only [h1,h3,map_zero,zero_mul,add_zero] using d.equation)
  refine ⟨_,_,ox,oy,eq,?_,hz⟩
  rw [← mul_div_assoc, div_eq_iff nw, ← map_mul, ← map_mul, d.coordinate]

end Q484.Signed

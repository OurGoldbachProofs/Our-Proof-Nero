import Q484.Signed.SigmaLocalScale
import Q484.Signed.SigmaAnalyticChart

namespace Q484.Signed
open PowerSeries Q484.Crystal

theorem sigma_ray_expansion_scale {K : Type*} [Field K] (a : Kˣ) (n : ℕ)
    (x : LaurentSeries K) (c : K)
    (h : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * x) c) :
    traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^n) *
      sigmaLaurentScale a x) ((a : K)⁻¹ ^ n * c) := by
  obtain ⟨u,hu,hc⟩ := h
  refine ⟨C (((a : K)^n)⁻¹) * rescale (a : K) u,?_,?_⟩
  · have ht := congrArg (sigmaLaurentScale a) hu.symm
    rw [map_mul,sigmaLaurentScale_series,sigmaLaurentScale_series,
      map_pow (rescale (a : K)),rescale_X,mul_pow,← map_pow] at ht
    rw [map_mul,← ht,← mul_assoc,← map_mul,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n a.ne_zero),map_one,one_mul]
  · rw [map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff,coeff_rescale,
      coeff_zero_eq_constantCoeff,hc,pow_zero,one_mul,inv_pow]

set_option maxHeartbeats 500000 in
theorem sigma_ray_expansion {K : Type*} [NormedField K] [CharZero K]
    (E : WeierstrassCurve K) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (x y : LaurentSeries K) (oy : y.order = -3)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (ht : -x/y = algebraMap (PowerSeries K) (LaurentSeries K) d.t) (a : Kˣ) :
    traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^2) *
      sigmaLaurentScale a x) ((a : K)⁻¹ ^ 2) ∧
    traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^3) *
      sigmaLaurentScale a y) (-((a : K)⁻¹ ^ 3)) := by
  constructor
  · simpa only [mul_one] using sigma_ray_expansion_scale a 2 x 1
      ⟨1 + X^2*v,hx.symm,by simp⟩
  have ny : y ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at oy; omega
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨⟨u,hu,_,hu0⟩,_⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w
    (by rw [d.tangent]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  have inv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by rw [hu0]; exact one_ne_zero)
  have hi := congrArg constantCoeff inv
  rw [map_mul,hu0,one_mul,map_one] at hi
  let ι := algebraMap (PowerSeries K) (LaurentSeries K)
  have hy : ι (X^3) * y = ι (-(1 + X^2*v) * u⁻¹) := by
    have h3 : (X : PowerSeries K)^3 = X^2 * d.t * u⁻¹ := by
      rw [hu,mul_assoc,mul_assoc,inv,mul_one,pow_succ]
    have hty : ι d.t * y = -x := by unfold ι; rw [← ht,div_mul_cancel₀ _ ny]
    change ι (X^2) * x = ι (1 + X^2 * v) at hx
    rw [h3,map_mul,map_mul,mul_right_comm,mul_assoc (ι (X^2)),hty,mul_neg,hx,map_mul,map_neg]
  simpa only [mul_neg_one] using sigma_ray_expansion_scale a 3 y (-1)
    ⟨-(1 + X^2*v) * u⁻¹,hy.symm,by simp [hi]⟩

end Q484.Signed

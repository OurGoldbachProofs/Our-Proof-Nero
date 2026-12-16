import Q484.Signed.SigmaLaurentOrigin

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [NormedField K] [CharZero K]

set_option maxHeartbeats 1200000 in
theorem sigma_origin_derivatives (D : Derivation K (LaurentSeries K) (LaurentSeries K))
    (hD : ∀ u : PowerSeries K, D (algebraMap (PowerSeries K) (LaurentSeries K) u) =
      algebraMap (PowerSeries K) (LaurentSeries K) (derivative u))
    (E : WeierstrassCurve K) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (x y : LaurentSeries K) (ox : x.order = -2) (oy : y.order = -3)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (ht : -x/y = algebraMap (PowerSeries K) (LaurentSeries K) d.t) :
    D x = 2*y ∧ D y = 3*x^2 + 2*algebraMap K (LaurentSeries K) E.a₂*x +
      algebraMap K (LaurentSeries K) E.a₄ := by
  let ι := algebraMap (PowerSeries K) (LaurentSeries K)
  have hc (a : K) : ι (C a) = algebraMap K (LaurentSeries K) a := by
    change ((C a : PowerSeries K) : LaurentSeries K) = _
    ext j
    rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    by_cases hj : j = 0
    · subst j
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C, hj]
  have nx : x ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at ox; omega
  have ny : y ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at oy; omega
  have nz : ι (X^2) ≠ 0 := fun h => pow_ne_zero 2 PowerSeries.X_ne_zero
    (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
  have tx : x * ι d.w = ι d.t := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,hx,← map_mul,d.coordinate,map_mul]
  have wy : y * ι d.w = -1 := by
    apply mul_left_cancel₀ nx
    rw [mul_left_comm,tx,← ht,mul_div_cancel₀ _ ny,mul_neg_one]
  have nw : ι d.w ≠ 0 := by intro h; rw [h,mul_zero] at wy; exact neg_ne_zero.mpr one_ne_zero wy.symm
  have dtw : derivative d.t * d.w - d.t * derivative d.w = -2*d.w := by
    rw [d.tangent,sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent]
    linear_combination 3 * d.equation
  have dt := congrArg ι dtw
  simp only [map_sub,map_mul,map_neg,map_ofNat] at dt
  have dw := congrArg ι (sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent)
  simp only [map_add,map_mul,map_pow,map_ofNat,hc,← tx] at dw
  have e := congrArg D tx
  have e' := congrArg D wy
  have hd (u : PowerSeries K) : D (ι u) = ι (derivative u) := hD u
  have hneg : D (-1) = 0 := by rw [← map_one (algebraMap K (LaurentSeries K)), ← map_neg, Derivation.map_algebraMap]
  simp only [Derivation.leibniz,smul_eq_mul,hd,hneg] at e e'
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 nw)
    linear_combination ι d.w * e + dt - ι (derivative d.w) * tx - 2 * ι d.w * wy
  · apply mul_right_cancel₀ (pow_ne_zero 2 nw)
    linear_combination ι d.w * e' - ι (derivative d.w) * wy + dw

end Q484.Signed


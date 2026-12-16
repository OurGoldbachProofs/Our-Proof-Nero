import Q484.Signed.SigmaLaurentDerivation

namespace Q484.Signed
open HahnSeries

theorem sigma_parameter_order {K : Type*} [Field K] [CharZero K]
    (x y : LaurentSeries K) (l : Kˣ) (oy : y.order < 0)
    (hx : sigmaLaurentD K x = algebraMap K (LaurentSeries K) (l : K) * (2*y)) :
    0 < (-x/y).order := by
  have ny : y ≠ 0 := by
    intro h
    rw [h, order_zero] at oy
    exact lt_irrefl _ oy
  have hc (i : ℤ) : (sigmaLaurentD K x).coeff i = (l : K) * (2 * y.coeff i) := by
    rw [hx, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul,
      sub_zero, two_mul, coeff_add, two_mul]
  have nx : x ≠ 0 := by
    intro h
    have he := hc y.order
    rw [h, map_zero, coeff_zero] at he
    exact (mul_ne_zero l.ne_zero (mul_ne_zero (by norm_num)
      (fun hz => ny (coeff_order_eq_zero.mp hz)))) he.symm
  have ho := HahnSeries.order_mul (div_ne_zero (neg_ne_zero.mpr nx) ny) ny
  rw [div_mul_cancel₀ _ ny, order_neg] at ho
  by_contra h
  have hi : x.order - 1 < y.order := by omega
  have he := (sigmaLaurentD_coeff x x.order).symm.trans (hc (x.order - 1))
  rw [coeff_eq_zero_of_lt_order hi, mul_zero, mul_zero] at he
  have hn : (x.order : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact nx (coeff_order_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn))

theorem sigma_origin_regular {K : Type*} [Field K] [CharZero K]
    (x y : LaurentSeries K) (l : Kˣ) (oy : 0 ≤ y.order)
    (hx : sigmaLaurentD K x = algebraMap K (LaurentSeries K) (l : K) * (2*y)) :
    0 ≤ x.order := by
  by_contra h
  have hi : x.order - 1 < y.order := by omega
  have he := sigmaLaurentD_coeff x x.order
  rw [hx, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_mul,
    sub_zero, two_mul, coeff_add, coeff_eq_zero_of_lt_order hi, add_zero, mul_zero] at he
  have hn : (x.order : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hz := coeff_order_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hn)
  rw [hz, order_zero] at h
  exact h le_rfl

end Q484.Signed


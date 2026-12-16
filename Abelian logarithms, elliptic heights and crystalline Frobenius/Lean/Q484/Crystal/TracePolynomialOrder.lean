import Mathlib

namespace Q484.Crystal
open Polynomial

variable {L U : Type*} [Field L] [CommRing U] [Algebra L U]

theorem trace_polynomial_order (f : U →ₐ[L] LaurentSeries L) (u : U)
    (ou : (f u).order = -2) (A : L[X]) (ha : A ≠ 0) :
    (f (aeval u A)).order = -2 * (A.natDegree : ℤ) := by
  have nu : f u ≠ 0 := by
    intro e
    rw [e, HahnSeries.order_zero] at ou
    omega
  have op (n : ℕ) : (f u ^ n).order = -2 * (n : ℤ) := by
    rw [HahnSeries.order_pow, ou, nsmul_eq_mul]
    ring
  have hc (i : ℤ) (hi : i ≤ -2 * (A.natDegree : ℤ)) :
      (f (aeval u A)).coeff i = A.coeff A.natDegree * (f u ^ A.natDegree).coeff i := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum, HahnSeries.coeff_sum, Finset.sum_eq_single A.natDegree]
    · rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, f.commutes, map_pow,
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    · intro n hn hne
      rw [Finset.mem_range] at hn
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, f.commutes, map_pow,
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_eq_zero_of_lt_order (x := f u ^ n) (i := i) (by rw [op]; omega),
        mul_zero]
    · simp
  have nc : (f u ^ A.natDegree).coeff (-2 * (A.natDegree : ℤ)) ≠ 0 := by
    rw [← op]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (pow_ne_zero _ nu)
  have na : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have nz := (hc _ le_rfl).trans_ne (mul_ne_zero na nc)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero nz)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [hc i hi.le, HahnSeries.coeff_eq_zero_of_lt_order (x := f u ^ A.natDegree)
    (i := i) (by rw [op]; exact hi), mul_zero]

end Q484.Crystal

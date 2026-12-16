import Q484.Crystal.TraceRegular

namespace Q484.Crystal
open HahnSeries
variable {L : Type*} [Field L]

theorem trace_origin_regular (V : WeierstrassCurve L) (x y : LaurentSeries L)
    (src : y^2 + algebraMap L (LaurentSeries L) V.a₁*x*y + algebraMap L (LaurentSeries L) V.a₃*y =
      x^3 + algebraMap L (LaurentSeries L) V.a₂*x^2 + algebraMap L (LaurentSeries L) V.a₄*x +
        algebraMap L (LaurentSeries L) V.a₆)
    (hx : 0 ≤ x.order) : 0 ≤ y.order := by
  by_contra! hy
  have ny : y ≠ 0 := by intro e; rw [e,order_zero] at hy; omega
  have oy : (y^2).order = 2 * y.order := by rw [order_pow, nsmul_eq_mul]; norm_num
  have hxy : (x*y).coeff (y^2).order = 0 := by
    by_cases nx : x = 0
    · simp [nx]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul nx ny]
    omega
  have hyy : y.coeff (y^2).order = 0 := coeff_eq_zero_of_lt_order (by omega)
  have hxx : x.coeff (y^2).order = 0 := coeff_eq_zero_of_lt_order (by omega)
  have hxx2 : (x^2).coeff (y^2).order = 0 := by
    apply coeff_eq_zero_of_lt_order
    rw [order_pow, nsmul_eq_mul]
    norm_num
    omega
  have hxx3 : (x^3).coeff (y^2).order = 0 := by
    apply coeff_eq_zero_of_lt_order
    rw [order_pow, nsmul_eq_mul]
    norm_num
    omega
  have hn : (y^2).order ≠ 0 := by omega
  rw [mul_assoc (algebraMap L (LaurentSeries L) V.a₁)] at src
  have h := congrArg (fun w : LaurentSeries L => w.coeff (y^2).order) src
  apply (coeff_order_eq_zero.not.mpr (pow_ne_zero 2 ny))
  simpa only [coeff_add, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    coeff_single_mul, sub_zero, coeff_single_of_ne hn, hxy, hyy, hxx, hxx2, hxx3,
    mul_zero, add_zero] using h

theorem trace_pole_transcendental {U : Type*} [Field U] [Algebra L U] [IsAlgClosed L]
    (f : U →ₐ[L] LaurentSeries L) (x : U) (hx : (f x).order < 0) : Transcendental L x := by
  intro h
  let E := IntermediateField.adjoin L ({x} : Set U)
  let : Algebra.IsAlgebraic L E := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hm : x ∈ E := IntermediateField.subset_adjoin L _ (Set.mem_singleton x)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E] at hm
  obtain ⟨a,ha⟩ := hm
  change algebraMap L U a = x at ha
  rw [← ha, f.commutes] at hx
  apply not_lt_of_ge _ hx
  rw [trace_order_regular]
  intro i hi
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact coeff_single_of_ne (by omega)

end Q484.Crystal



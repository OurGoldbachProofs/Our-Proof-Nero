import Q484.Crystal.TraceFormalSeries

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [Field K]

theorem sigma_laurent_order_of_coeff (f : PowerSeries K) (n : ℕ)
    (hn : coeff n f ≠ 0) (hz : ∀ i < n, coeff i f = 0) :
    (algebraMap (PowerSeries K) (LaurentSeries K) f).order = (n : ℤ) := by
  change (f : LaurentSeries K).order = _
  have nz : (f : LaurentSeries K).coeff (n : ℤ) ≠ 0 := by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), show (n : ℤ).natAbs = n by omega]
    exact hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero nz)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · exact hz _ (by omega)

set_option maxHeartbeats 800000 in
theorem sigma_laurent_chart (E : WeierstrassCurve K) (t w u : PowerSeries K)
    (ht : constantCoeff t = 0) (ht' : coeff 1 t = 1)
    (hw : w = X^3 * u) (hu : constantCoeff u = 1)
    (eq : w = t^3 + C E.a₁*t*w + C E.a₂*t^2*w + C E.a₃*w^2 + C E.a₄*t*w^2 + C E.a₆*w^3) :
    let ι := algebraMap (PowerSeries K) (LaurentSeries K)
    let x := ι t / ι w
    let y := -1 / ι w
    x.order = -2 ∧ y.order = -3 ∧
      (y^2 + algebraMap K (LaurentSeries K) E.a₁*x*y + algebraMap K (LaurentSeries K) E.a₃*y =
       x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 + algebraMap K (LaurentSeries K) E.a₄*x +
       algebraMap K (LaurentSeries K) E.a₆) ∧ -x/y = ι t ∧ ι w ≠ 0 := by
  let ι := algebraMap (PowerSeries K) (LaurentSeries K)
  have ot : (ι t).order = 1 := by
    exact sigma_laurent_order_of_coeff t 1 (by rw [ht']; exact one_ne_zero)
      (by intro i hi; rw [show i = 0 by omega, coeff_zero_eq_constantCoeff, ht])
  have ow : (ι w).order = 3 := by
    apply sigma_laurent_order_of_coeff w 3
    · rw [hw, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, hu]
      exact one_ne_zero
    · intro i hi
      rw [hw, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)]
  have nt : ι t ≠ 0 := by intro h; rw [h, HahnSeries.order_zero] at ot; omega
  have nw : ι w ≠ 0 := by intro h; rw [h, HahnSeries.order_zero] at ow; omega
  refine ⟨?_, ?_, ?_, ?_, nw⟩
  · have h := HahnSeries.order_mul (div_ne_zero nt nw) nw
    rw [div_mul_cancel₀ _ nw, ot, ow] at h
    change (ι t / ι w).order = -2
    omega
  · have h := HahnSeries.order_mul (div_ne_zero (neg_ne_zero.mpr one_ne_zero) nw) nw
    rw [div_mul_cancel₀ _ nw, HahnSeries.order_neg, HahnSeries.order_one, ow] at h
    change (-1 / ι w).order = -3
    omega
  · have hc (a : K) : ι (C a) = algebraMap K (LaurentSeries K) a := by
      change ((C a : PowerSeries K) : LaurentSeries K) = _
      ext i
      rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
      by_cases hi : i = 0
      · subst i
        simp
      · rw [HahnSeries.coeff_single_of_ne (by omega)]
        split_ifs
        · rfl
        · simp [PowerSeries.coeff_C, hi]
    have h := congrArg ι eq
    simp only [map_add, map_mul, map_pow, hc] at h
    apply mul_right_cancel₀ (pow_ne_zero 3 nw)
    dsimp only [ι] at h nw ⊢
    linear_combination (norm := (field_simp; ring)) h
  · change -(ι t / ι w) / (-1 / ι w) = ι t
    field_simp

theorem sigma_laurent_long (E : WeierstrassCurve K) :
    ∃ x y : LaurentSeries K, x.order = -2 ∧ y.order = -3 ∧
      (y^2 + algebraMap K (LaurentSeries K) E.a₁*x*y + algebraMap K (LaurentSeries K) E.a₃*y =
       x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 + algebraMap K (LaurentSeries K) E.a₄*x +
       algebraMap K (LaurentSeries K) E.a₆) ∧ -x/y = algebraMap (PowerSeries K) (LaurentSeries K) X := by
  obtain ⟨u,hu,he⟩ := Q484.Crystal.trace_formal_series_unit E
  obtain ⟨ox,oy,eq,hz,_⟩ := sigma_laurent_chart E X (X^3 * (u : PowerSeries K)) u
    constantCoeff_X (by simp) rfl hu he
  exact ⟨_,_,ox,oy,eq,hz⟩

end Q484.Signed



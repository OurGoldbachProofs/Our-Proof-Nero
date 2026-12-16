import Q484.Crystal.TraceFormalLift
import Q484.Crystal.TraceFormalUnique

namespace Q484.Signed
open PowerSeries Q484.Crystal
variable {K : Type*} [Field K]

set_option maxHeartbeats 800000 in
private theorem sigma_ordinate_equation (E : WeierstrassCurve K) (x y : LaurentSeries K)
    (ny : y ≠ 0)
    (h : y^2 + algebraMap K (LaurentSeries K) E.a₁*x*y + algebraMap K (LaurentSeries K) E.a₃*y =
      x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 + algebraMap K (LaurentSeries K) E.a₄*x +
        algebraMap K (LaurentSeries K) E.a₆)
    (t w : PowerSeries K) (ht : -x/y = algebraMap (PowerSeries K) (LaurentSeries K) t)
    (hw : algebraMap (PowerSeries K) (LaurentSeries K) w = -1/y) :
    w = t^3 + algebraMap K (PowerSeries K) E.a₁*t*w + algebraMap K (PowerSeries K) E.a₂*t^2*w +
      algebraMap K (PowerSeries K) E.a₃*w^2 + algebraMap K (PowerSeries K) E.a₄*t*w^2 +
        algebraMap K (PowerSeries K) E.a₆*w^3 := by
  have hc (a : K) : algebraMap (PowerSeries K) (LaurentSeries K) (algebraMap K (PowerSeries K) a) =
      algebraMap K (LaurentSeries K) a := by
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
  apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
  simp only [map_add, map_mul, map_pow, hc, hw, ← ht]
  apply mul_right_cancel₀ (pow_ne_zero 3 ny)
  linear_combination (norm := (field_simp; ring)) -h

private theorem sigma_ordinate_order (y : LaurentSeries K) (oy : y.order < 0) :
    y ≠ 0 ∧ 0 < (-1/y).order := by
  have ny : y ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at oy; omega
  have h := HahnSeries.order_mul (div_ne_zero (neg_ne_zero.mpr one_ne_zero) ny) ny
  rw [div_mul_cancel₀ _ ny,HahnSeries.order_neg,HahnSeries.order_one] at h
  exact ⟨ny, by omega⟩

theorem sigma_laurent_unique (E : WeierstrassCurve K) (x y u v : LaurentSeries K)
    (oy : y.order < 0) (ov : v.order < 0) (ot : 0 < (-u/v).order)
    (h : y^2 + algebraMap K (LaurentSeries K) E.a₁*x*y + algebraMap K (LaurentSeries K) E.a₃*y =
      x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 + algebraMap K (LaurentSeries K) E.a₄*x +
        algebraMap K (LaurentSeries K) E.a₆)
    (h' : v^2 + algebraMap K (LaurentSeries K) E.a₁*u*v + algebraMap K (LaurentSeries K) E.a₃*v =
      u^3 + algebraMap K (LaurentSeries K) E.a₂*u^2 + algebraMap K (LaurentSeries K) E.a₄*u +
        algebraMap K (LaurentSeries K) E.a₆)
    (e : -x/y = -u/v) : x = u ∧ y = v := by
  obtain ⟨ny,ow⟩ := sigma_ordinate_order y oy
  obtain ⟨nv,ow'⟩ := sigma_ordinate_order v ov
  obtain ⟨t,ht,et⟩ := trace_formal_lift _ ot
  obtain ⟨w,hw,ew⟩ := trace_formal_lift _ ow
  obtain ⟨w',hw',ew'⟩ := trace_formal_lift _ ow'
  have eq := trace_formal_unique E t w w' ht hw hw'
    (sigma_ordinate_equation E x y ny h t w (e.trans et.symm) ew)
    (sigma_ordinate_equation E u v nv h' t w' et.symm ew')
  have ey : -1/y = -1/v := by rw [← ew, ← ew', eq]
  rw [neg_div,neg_div,one_div,one_div] at ey
  have ey' : y = v := inv_injective (neg_injective ey)
  subst v
  have ex := congrArg (fun z => z * y) e
  rw [div_mul_cancel₀ _ ny, div_mul_cancel₀ _ ny] at ex
  exact ⟨neg_injective ex, rfl⟩

end Q484.Signed



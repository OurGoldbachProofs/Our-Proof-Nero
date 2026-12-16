import Q484.Signed.SigmaParameterOrder
import Q484.Signed.SigmaOriginPullDY
import Q484.Signed.SigmaLiftODE
import Q484.Signed.SigmaParameterPull

namespace Q484.Signed
open PowerSeries Q484.Crystal

set_option maxHeartbeats 900000 in
private theorem sigma_ray_lift {K : Type*} [NormedField K] [CharZero K]
    (E : WeierstrassCurve K) {v : PowerSeries K} (htarget : SigmaFormalChart E v)
    (l : Kˣ) (t w : LaurentSeries K) (ot : 0 < t.order) (ow : 0 < w.order)
    (dt : sigmaLaurentD K t = algebraMap K (LaurentSeries K) (l : K) *
      (1 - algebraMap K (LaurentSeries K) E.a₂*t^2 -
        2*algebraMap K (LaurentSeries K) E.a₄*t*w - 3*algebraMap K (LaurentSeries K) E.a₆*w^2))
    (dw : sigmaLaurentD K w = algebraMap K (LaurentSeries K) (l : K) *
      (3*t^2 + 2*algebraMap K (LaurentSeries K) E.a₂*t*w + algebraMap K (LaurentSeries K) E.a₄*w^2)) :
    t = sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) htarget.t) ∧
    w = sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) htarget.w) := by
  obtain ⟨a,ha,rfl⟩ := trace_formal_lift _ ot
  obtain ⟨b,hb,rfl⟩ := trace_formal_lift _ ow
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_ne_iff] at ha hb
  have hc (c : K) : algebraMap (PowerSeries K) (LaurentSeries K) (C c) =
      algebraMap K (LaurentSeries K) c := by
    change ((C c : PowerSeries K) : LaurentSeries K) = _
    ext i
    rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C, hi]
  rw [sigmaLaurentD_series] at dt dw
  rw [sigmaLaurentScale_series,sigmaLaurentScale_series]
  suffices h : a = rescale (l : K) htarget.t ∧ b = rescale (l : K) htarget.w from
    ⟨congrArg _ h.1,congrArg _ h.2⟩
  refine sigma_scaled_ode E htarget l a b ha hb ?_ ?_
  · apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    simpa only [map_mul, map_sub, map_one, map_ofNat, map_pow, hc] using dt
  · apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    simpa only [map_mul, map_add, map_ofNat, map_pow, hc] using dw

variable {K : Type*} [NormedField K] [CharZero K]
    (E : WeierstrassCurve K) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (l : Kˣ) (x y : LaurentSeries K) (oy : y.order < 0)
    (he : y^2 = x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 +
      algebraMap K (LaurentSeries K) E.a₄*x + algebraMap K (LaurentSeries K) E.a₆)
    (hx : sigmaLaurentD K x = algebraMap K (LaurentSeries K) (l : K) * (2*y))

include oy he hx in
theorem sigma_ray_ode :
    -x/y = sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) d.t) ∧
    -1/y = sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) d.w) := by
  have ny : y ≠ 0 := by
    intro hy
    rw [hy,HahnSeries.order_zero] at oy
    exact lt_irrefl _ oy
  have ow : 0 < (-1/y).order := by
    have h := HahnSeries.order_mul (div_ne_zero (neg_ne_zero.mpr one_ne_zero) ny) ny
    rw [div_mul_cancel₀ _ ny,HahnSeries.order_neg,HahnSeries.order_one] at h
    omega
  have ot := sigma_parameter_order x y l oy hx
  have hy := sigma_origin_pull_dy E (l : K) x y ny he hx
  obtain ⟨dt,dw⟩ := sigma_pull_ode E (l : K) x y ny he hx hy
  exact sigma_ray_lift E d l (-x/y) (-1/y) ot ow dt dw

include oy he hx in
set_option maxHeartbeats 1400000 in
theorem sigma_ray_coordinates [IsAlgClosed K] [IsUltrametricDist K] [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    x = sigmaLaurentScale l (sigmaCanonical h1 h3 d 0 (traceGenericX E.toAffine)) ∧
    y = sigmaLaurentScale l (sigmaCanonical h1 h3 d 0 (traceGenericY E.toAffine)) := by
  have et := (sigma_ray_ode E d l x y oy he hx).1
  obtain ⟨_,ov,eq,_,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  have es := congrArg (sigmaLaurentScale l) ht
  rw [map_div₀,map_neg] at es
  have e := et.trans es.symm
  refine sigma_laurent_unique E _ _ _ _ oy ?_ ?_ ?_ ?_ e
  · rw [sigma_scale_order,ov]
    norm_num
  · rw [← e]
    exact sigma_parameter_order x y l oy hx
  · simpa only [h1,h3,map_zero,zero_mul,add_zero] using he
  · simpa only [h1,h3,map_zero,zero_mul,add_zero] using
      sigma_short_scale E (traceGenericX E.toAffine) (traceGenericY E.toAffine)
        (sigmaCanonical h1 h3 d 0) l h1 h3 eq

end Q484.Signed

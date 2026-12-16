import Q484.Crystal.TraceFormalLift
import Q484.Signed.SigmaScaledODE
import Q484.Signed.SigmaLocalScale
import Q484.Signed.SigmaLaurentDerivation

namespace Q484.Signed
open PowerSeries Q484.Crystal

set_option maxHeartbeats 900000 in
theorem sigma_lift_ode {K : Type*} [NormedField K] [CharZero K]
    (E : WeierstrassCurve K) {v : PowerSeries K} (htarget : SigmaFormalChart E v)
    (l : Kˣ) (t w : LaurentSeries K) (ot : 0 < t.order) (ow : 0 < w.order)
    (dt : sigmaLaurentD K t = algebraMap K (LaurentSeries K) (l : K) *
      (1 - algebraMap K (LaurentSeries K) E.a₂*t^2 -
        2*algebraMap K (LaurentSeries K) E.a₄*t*w - 3*algebraMap K (LaurentSeries K) E.a₆*w^2))
    (dw : sigmaLaurentD K w = algebraMap K (LaurentSeries K) (l : K) *
      (3*t^2 + 2*algebraMap K (LaurentSeries K) E.a₂*t*w + algebraMap K (LaurentSeries K) E.a₄*w^2)) :
    t = sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) htarget.t) := by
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
  rw [sigmaLaurentScale_series]
  apply congrArg (algebraMap (PowerSeries K) (LaurentSeries K))
  refine (sigma_scaled_ode E htarget l a b ha hb ?_ ?_).1
  · apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    simpa only [map_mul, map_sub, map_one, map_ofNat, map_pow, hc] using dt
  · apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    simpa only [map_mul, map_add, map_ofNat, map_pow, hc] using dw

end Q484.Signed

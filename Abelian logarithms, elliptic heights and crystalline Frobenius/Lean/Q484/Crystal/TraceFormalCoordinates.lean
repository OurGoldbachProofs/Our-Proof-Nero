import Q484.Crystal.TraceFormalSeries
import Q484.Crystal.TraceFormalLift
import Q484.Crystal.TraceFormalEquation
import Q484.Crystal.TraceFormalUnique

namespace Q484.Crystal
open PowerSeries
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem trace_zero_constant {w : PowerSeries L} (h : constantCoeff w = 0) :
    w ∈ IsLocalRing.maximalIdeal (PowerSeries L) := by
  apply (IsLocalRing.mem_maximalIdeal _).mpr
  intro hu
  have he := hu.map constantCoeff
  rw [h] at he
  exact not_isUnit_zero he

theorem trace_formal_coordinates (K : Subfield L) (T : WeierstrassCurve K)
    (V : WeierstrassCurve L) (hV : V = T.map K.subtype)
    (f : U →ₐ[L] LaurentSeries L) (u v : U) (ov : (f v).order = -3)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (z : -f u / f v = algebraMap (PowerSeries L) (LaurentSeries L) X) :
    (∀ n, (f u).coeff n ∈ K) ∧ (∀ n, (f v).coeff n ∈ K) := by
  have nv : f v ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at ov; omega
  obtain ⟨w,hw,ew⟩ := trace_formal_ordinate_lift (f v) ov
  obtain ⟨r,hr,er⟩ := trace_formal_series T
  have hr' : constantCoeff (PowerSeries.map K.subtype r) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hr, map_zero]
  have e : w = PowerSeries.map K.subtype r := by
    refine trace_formal_unique V X w _ (trace_zero_constant constantCoeff_X) hw
      (trace_zero_constant hr') (trace_formal_equation V f u v ov src z w ew) ?_
    subst V
    simpa only [map_add,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C,
      WeierstrassCurve.map] using! congrArg (PowerSeries.map K.subtype) er
  let D := (traceLaurentMap K).fieldRange
  have hv : -1 / f v ∈ D := by rw [← ew,e]; exact trace_formal_map_mem K r
  have hv' : f v ∈ D := by
    rw [neg_div,one_div] at hv
    simpa only [neg_neg,inv_inv] using D.inv_mem (D.neg_mem hv)
  have hz : -f u / f v ∈ D := by
    rw [z]
    simpa only [PowerSeries.map_X] using trace_formal_map_mem K X
  have hu : f u ∈ D := by
    have h := D.neg_mem (D.mul_mem hz hv')
    rwa [div_mul_cancel₀ _ nv,neg_neg] at h
  exact ⟨(traceLaurentMap_mem_iff K _).mp hu,(traceLaurentMap_mem_iff K _).mp hv'⟩

end Q484.Crystal




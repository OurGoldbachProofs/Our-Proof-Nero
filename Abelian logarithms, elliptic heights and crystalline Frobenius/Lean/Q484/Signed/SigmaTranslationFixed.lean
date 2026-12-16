import Q484.Crystal.TraceOriginPole

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine Filter

theorem sigma_translation_fixed {K : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    [DecidableEq K] {E : WeierstrassCurve K} [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (x : E.toAffine.FunctionField) (hx : ∀ P, A.τ P x = x) :
    ∃ c : K, x = algebraMap K E.toAffine.FunctionField c := by
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  refine ⟨(A.F 0 x).coeff 0, ?_⟩
  apply trace_function_injective A.F A.regular
  apply Germ.coe_eq.mpr
  filter_upwards with P
  have he := A.translate 0 P x
  rw [hx, zero_add] at he
  change (A.F P x).coeff 0 = (A.F P (algebraMap K E.toAffine.FunctionField
    ((A.F 0 x).coeff 0))).coeff 0
  rw [(A.F P).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, he]

end Q484.Signed


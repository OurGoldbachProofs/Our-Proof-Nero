import Q484.Curve.KernelEmbedding
import Q484.Curve.AbsoluteFive
import Q484.Curve.GaussianCoefficients
import Q484.Curve.SchemeStrict
import Q484.Curve.TraceLogWitness
import Q484.Rank.BaseGalois

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq Ω] (A : AbelianVariety ℚ)
    (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
        (e (σ • x)).val (absoluteFive σ j))
    (hr : Module.finrank ℤ A.points = 2)

include split hr in
theorem traceScalarStrict (k : Type*) [Field k] [CharZero k] (L : GeoPoints →+ k) (a : k)
    (scalar : ∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x) :
    divisionSet (A.extend Ω).range ⊂
      logPreimage (A.extend Ω).range ((traceLog L).comp e.toAddMonoidHom) k := by
  let u := e.toAddMonoidHom.comp (A.extend Ω)
  have hi : Function.Injective u := e.injective.comp (A.extend_injective Ω)
  have hrange : Module.finrank ℤ u.range = 2 :=
    (LinearEquiv.ofInjective u.toIntLinearMap hi).finrank_eq.symm.trans hr
  obtain ⟨T,hT,hinf⟩ := rankTwoInfinite u.range hrange
  have he : (A.extend Ω).range.map e.toAddMonoidHom = u.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,rfl⟩
  apply scheme_strict e _ u.range he _ (traceLog L) (LinearEquiv.refl k _) (fun _ => rfl)
  apply ellipticTrace_strict _ algebraicI algebraicI_sq algebraicConj algebraicConj_I
    (absoluteFive algebraicConjAlg).symm _ T hT hinf L a scalar
  rintro _ ⟨y,rfl⟩ j
  have hc (z : GeoPoints) : ellipticConj algebraicConj z =
      descentPointMap algebraicConjAlg.toRingEquiv.toRingHom z := by cases z <;> rfl
  rw [hc]
  have hs := split algebraicConjAlg (A.extend Ω y) ((absoluteFive algebraicConjAlg).symm j)
  rw [Equiv.apply_symm_apply,show algebraicConjAlg • A.extend Ω y = A.extend Ω y from
    smul_extendPoints algebraicConjAlg y] at hs
  exact hs

include split hr in
theorem traceScalarStrictWitness (k : Type*) [NontriviallyNormedField k] [CharZero k]
    (L : GeoPoints →+ k) (a : k)
    (scalar : ∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x) :
    divisionSet (A.extend Ω).range ⊂
      logPreimage (A.extend Ω).range (traceLogWitness e L) k :=
  traceScalarStrict A e split hr k L a scalar

#print axioms traceScalarStrictWitness
end
end Q484.Curve

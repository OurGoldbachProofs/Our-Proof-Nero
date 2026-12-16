import Q484.Curve.EllipticAction
import Q484.Curve.GaussianCoefficients
import Q484.Curve.PointTrace

namespace Q484.Curve
open WeierstrassCurve.Affine

local notation "F" => AlgebraicClosure ℚ
variable [DecidableEq (AlgebraicClosure ℚ)]

theorem pointCM_sur (σ : F ≃ₐ[ℚ] F) :
    Function.Surjective (descentPointMap σ.toRingEquiv.toRingHom) := by
  intro P
  refine ⟨descentPointMap σ.symm.toRingEquiv.toRingHom P, ?_⟩
  rw [descentPointMap_comp]
  have h : σ.toRingEquiv.toRingHom.comp σ.symm.toRingEquiv.toRingHom = RingHom.id F := by
    ext x
    exact σ.apply_symm_apply x
  rw [h, descentPointMap_id]

private theorem pointCM_conj (σ : F ≃ₐ[ℚ] F) (P : (descentCurve F).Point) :
    descentPointMap σ.toRingEquiv.toRingHom P = ellipticConj σ.toRingEquiv P := by
  cases P <;> rfl

theorem pointCM_neg (σ : F ≃ₐ[ℚ] F) (h : σ algebraicI = -algebraicI)
    (P : (descentCurve F).Point) :
    descentPointMap σ.toRingEquiv.toRingHom (ellipticCM algebraicI algebraicI_sq P) =
      -ellipticCM algebraicI algebraicI_sq (descentPointMap σ.toRingEquiv.toRingHom P) := by
  rw [pointCM_conj, pointCM_conj]
  exact ellipticCM_reverse _ _ _ h P

theorem pointCM_pos (σ : F ≃ₐ[ℚ] F) (h : σ algebraicI = algebraicI)
    (P : (descentCurve F).Point) :
    descentPointMap σ.toRingEquiv.toRingHom (ellipticCM algebraicI algebraicI_sq P) =
      ellipticCM algebraicI algebraicI_sq (descentPointMap σ.toRingEquiv.toRingHom P) := by
  let τ := algebraicConjAlg
  let ρ := σ.trans τ
  have hr : ρ algebraicI = -algebraicI := by
    change τ (σ algebraicI) = _
    rw [h]
    exact algebraicConjAlg_I
  have hc (Q : (descentCurve F).Point) :
      descentPointMap τ.toRingEquiv.toRingHom (descentPointMap σ.toRingEquiv.toRingHom Q) =
        descentPointMap ρ.toRingEquiv.toRingHom Q := by
    cases Q <;> rfl
  apply descentPointMap_injective τ.toRingEquiv.toRingHom
  rw [hc, pointCM_neg ρ hr, pointCM_neg τ algebraicConjAlg_I, hc]

end Q484.Curve


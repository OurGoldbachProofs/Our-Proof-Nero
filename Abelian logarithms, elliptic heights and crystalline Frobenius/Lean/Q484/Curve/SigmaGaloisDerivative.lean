import Q484.Curve.SigmaTwistLie
import Q484.Curve.GeometricEndLog
import Q484.Rank.TangentMono

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] sigmaLieInvPair sigmaLieInvPairSymm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
  {d : ℕ} (C : A.parameters (Fin d)) (good : A.goodParameters C)

local notation "E" => ℚ ⊗[ℤ] fieldEndRing A F
local notation "G" => F ≃ₐ[k] F

private theorem sigmaCoordinateDerivative (f : A.variety ⟶ A.variety) [IsMonHom f] :
    Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (C.pull f (MonObj.one_comp (X := fieldSource F) f))) =
      (lieParameterEquiv A C good).toLinearMap.comp
        ((factorDifferential A A f).comp (lieParameterEquiv A C good).symm.toLinearMap) := by
  let b := lieParameterEquiv A C good
  let M := A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
    (C.pull f (MonObj.one_comp (X := fieldSource F) f))
  have he : M = LinearMap.toMatrix' (b.toLinearMap.comp
      ((factorDifferential A A f).comp b.symm.toLinearMap)) := by
    ext r j
    let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C good) j
    have hj : b.symm (Pi.single j 1) = v := by
      apply b.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C good) j).symm
    obtain ⟨w,hw,hc⟩ := mono_push A A f C v
    have hw' : factorDifferential A A f v = w := tangentPoint_injective
      ((TraceTangent.projected_exists A.variety A.variety A.origin A.origin f
        (MonObj.one_comp (X := fieldSource F) f) v).choose_spec.trans hw.symm)
    change chartDerivative (C.pull f (MonObj.one_comp (X := fieldSource F) f)) v r =
      chartDerivative C (factorDifferential A A f (b.symm (Pi.single j 1))) r
    rw [hj,hw',hc]
  change Matrix.toLin' M = _
  rw [he,Matrix.toLin'_toMatrix']

theorem sigmaGaloisDerivative [IsAlgClosed F] [CharZero F]
    (ρ : E →+* Module.End F (Fin d → F))
    (deriv : ∀ g : A.variety ⟶ A.variety, ∀ [IsMonHom g],
      ρ (rationalTensor _ (fieldEnd A F g)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull g (MonObj.one_comp (X := fieldSource F) g))))
    (act : G →* (E ≃ₐ[ℚ] E))
    (hact : letI := modelAction A B iso
            ∀ (σ : G) (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g],
            mapPoints A A g = conjugateAdd σ (mapPoints A A f) →
              act σ (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g))
    (σ : G) :
    ∃ H : (Fin d → F) ≃ₛₗ[σ.toRingEquiv.toRingHom] (Fin d → F),
      ∀ u x, H (ρ u x) = ρ (act σ u) (H x) := by
  letI := modelAction A B iso
  let b := lieParameterEquiv A C good
  let s := sigmaLieEquiv A B iso σ
  let H : (Fin d → F) ≃ₛₗ[σ.toRingEquiv.toRingHom] (Fin d → F) :=
    { toFun := fun x => b (s (b.symm x))
      invFun := fun x => b (s.symm (b.symm x))
      left_inv := fun x => by
        change b (s.symm (b.symm (b (s (b.symm x))))) = x
        rw [b.symm_apply_apply,s.symm_apply_apply,b.apply_symm_apply]
      right_inv := fun x => by
        change b (s (b.symm (b (s.symm (b.symm x))))) = x
        rw [b.symm_apply_apply,s.apply_symm_apply,b.apply_symm_apply]
      map_add' := by
        intro x y
        rw [map_add b.symm,map_add s,map_add b]
      map_smul' := by intros; rw [map_smul,map_smulₛₗ,map_smul] }
  refine ⟨H,fun u x => ?_⟩
  have hi (f : A.variety ⟶ A.variety) [IsMonHom f] :
      H (ρ (rationalTensor _ (fieldEnd A F f)) x) =
        ρ (act σ (rationalTensor _ (fieldEnd A F f))) (H x) := by
    obtain ⟨g,hg,eg⟩ := modelConjugate A A B B iso iso f σ
    rw [hact σ f g eg,deriv,deriv,sigmaCoordinateDerivative,sigmaCoordinateDerivative]
    change b (s (b.symm (b (factorDifferential A A f (b.symm x))))) =
      b (factorDifferential A A g (b.symm (b (s (b.symm x)))))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact congrArg b (sigmaLie_comm A B iso σ f g eg (b.symm x))
  obtain ⟨n,hn,t,ht⟩ := rationalTensor_denominator u
  obtain ⟨f,hf,he⟩ := t.property
  have et : t = fieldEnd A F f := Subtype.ext (AddMonoidHom.ext he)
  rw [et] at ht
  have h := hi f
  rw [← ht,map_zsmul ρ,map_zsmul (act σ),map_zsmul ρ] at h
  change H (n • ρ u x) = n • ρ (act σ u) (H x) at h
  rw [map_zsmul,← Int.cast_smul_eq_zsmul F,← Int.cast_smul_eq_zsmul F] at h
  exact smul_right_injective _ (Int.cast_ne_zero.mpr hn : (n : F) ≠ 0) h

end Q484.Curve

import Q484.Curve.FieldLieRepresentation
import Q484.Curve.FieldDifferential
import Q484.Curve.MixedJacobian

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] endRatAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (A : AbelianVariety F) {g : ℕ} (C : A.parameters (Fin g)) (hc : A.goodParameters C)

theorem geometricEndDivisible (ff : A.MilneFiniteFlat) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun x : A.pointsOver F => n • x) := by
  have hi : fieldSpecMap F F = 𝟙 (Spec (.of F)) := by
    change Spec.map (𝟙 (CommRingCat.of F)) = _
    rw [Spec.map_id]
  unfold AbelianVariety.pointsOver
  rw [hi]
  intro n hn x
  obtain ⟨hf,hflat⟩ := ff n hn
  have := A.finite_flat_onto (A.multiplication n).left
  exact A.multiplication_surjective n x

theorem geometricEndDifferential (ff : A.MilneFiniteFlat) :
    ∃ ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin g → F),
      ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor (fieldEndRing A F) (fieldEnd A F f)) =
      Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
        (C.pull f (MonObj.one_comp (X := fieldSource F) f))) := by
  let E := lieParameterEquiv A C hc
  obtain ⟨r,hr⟩ := fieldEndRepresentation (S := Module.End F (Fin g → F))
    A F (geometricEndDivisible A ff)
    (fun f _ => E.toLinearMap.comp ((factorDifferential A A f).comp E.symm.toLinearMap))
    (by
      rw [factorDifferential_id]
      apply LinearMap.ext
      intro x
      exact E.apply_symm_apply x)
    (by
      intro f h _ _ _
      rw [factorDifferential_add]
      apply LinearMap.ext
      intro x
      exact map_add E (factorDifferential A A f (E.symm x)) (factorDifferential A A h (E.symm x)))
    (by
      intro f h _ _
      rw [factorDifferential_comp]
      apply LinearMap.ext
      intro x
      change E (factorDifferential A A f (factorDifferential A A h (E.symm x))) =
        E (factorDifferential A A f (E.symm (E (factorDifferential A A h (E.symm x)))))
      rw [LinearEquiv.symm_apply_apply])
  refine ⟨rationalDifferential r,?_⟩
  intro f hf
  refine (rationalDifferential_apply r (fieldEnd A F f)).trans ((hr f).trans ?_)
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin']
  ext i j
  let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C hc) j
  have hv : E.symm (Pi.single j 1) = v := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C hc) j).symm
  change E (factorDifferential A A f (E.symm (Pi.single j 1))) i = _
  rw [hv]
  exact factorGermEval A A f C v i

end Q484.Curve

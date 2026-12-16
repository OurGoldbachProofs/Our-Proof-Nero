import Q484.Curve.ModelRationalLie
import Q484.Curve.RationalLieMultiplicity
import Q484.Curve.RationalLieTransport
import Q484.Curve.RationalLieModule
import Q484.Curve.IntegralLieIntertwine

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix

set_option maxHeartbeats 3200000 in
theorem modelMultiplicity {F D σ : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] [Fintype σ]
    {n d : ℕ} (B : AbelianVariety ℚ) (ff : (modelBaseObject B F).MilneFiniteFlat)
    (C : (modelBaseObject B F).parameters (Fin d))
    (hc : (modelBaseObject B F).goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (hT : ∀ (j : σ) (b : Fin (a j)) (g : B.variety ⟶ B.variety) [IsMonHom g],
      (Matrix.of fun v k => T (Pi.single k 1) ⟨j,v,b⟩) *
        (modelBaseObject B F).trivialExtension.coordinateMatrix C
          ((modelBaseObject B F).trivial_goodParameters C hc)
          (C.pull (fieldEndLift (modelBaseObject B F) B (modelBaseIso B F) g)
            (MonObj.one_comp (X := fieldSource F)
              (fieldEndLift (modelBaseObject B F) B (modelBaseIso B F) g))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) j *
        (Matrix.of fun v k => T (Pi.single k 1) ⟨j,v,b⟩)) :
    ∃ b : ℕ, ∀ j, a j = b * n := by
  let A := modelBaseObject B F
  let i := modelBaseIso B F
  obtain ⟨r₀,E,hE⟩ := modelRationalLie B F (fieldEndDivisible A B i ff)
  obtain ⟨r,hr⟩ := fieldLieRepresentation A B i ff
  obtain ⟨modD,tower,act⟩ := rationalLieModule r₀ R
  letI := lieSpace_finite B.variety B.origin
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) R.symm
  let ρ := (fieldDifferential r).comp e.toAlgHom
  let U := (lieParameterEquiv A C hc).trans T
  have h := integralLieIntertwine A B i C hc R W a T hT r hr
  have hU := all_end_intertwine R a U W ρ (fun j s => h s j)
  refine ⟨Module.finrank D (lieSpace B.variety B.origin), fun s =>
    rationalLieMultiplicity W ρ a U hU E (rationalLieTransport R ρ E ?_) s⟩
  intro t v
  obtain ⟨g,hg,rfl⟩ := fieldEnd_surjective B F t
  let z := rationalTensor (fieldEndRing B F) (fieldEnd B F g)
  have he : ρ ((1 : F) ⊗ₜ[ℚ] R z) = factorDifferential A A (fieldEndLift A B i g) := by
    change fieldDifferential r ((1 : F) ⊗ₜ[ℚ] R.symm (R z)) = _
    rw [R.symm_apply_apply]
    exact (fieldDifferential_apply r (fieldEnd B F g)).trans (hr g)
  rw [he,act]
  exact (hE g).2 v

end Q484.Curve

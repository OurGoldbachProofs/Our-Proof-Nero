import Q484.Curve.SigmaModelAction
import Q484.Curve.SigmaPeriodDichotomy
import Q484.Curve.SigmaRegular
import Q484.Curve.SigmaGaloisDerivative
import Q484.Curve.SigmaGaloisTransport
import Q484.Curve.SigmaContainsBase

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct Matrix CategoryTheory.MonObj ComplexConjugate
attribute [local instance] endRatAlgebra
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {k F : Type} [Field k] [Field F] [CharZero k] [CharZero F] [Algebra k F]
    [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F] [Countable F] [Algebra F ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)

include L p ff polar in
theorem sigmaModelDichotomy {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    {n d m : ℕ} {σ : Type*} [Fintype σ]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (hT : ∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))))
    (inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F))
    (hinc : ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) = rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f)))
    [Nontrivial (ℚ ⊗[ℤ] fieldEndRing A F)] [FiniteDimensional ℚ (ℚ ⊗[ℤ] fieldEndRing A F)]
    {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M] [IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (hg : d = ∑ s, n * a s) (hd : finrank ℚ D = Fintype.card σ * n ^ 2)
    (small : ∃ s, m*n < a s)
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (nat : ∀ (u : (ℚ ⊗[ℤ] fieldEndRing A F)) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)
    :
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    S = (inc.comp R.symm.toAlgHom).range ∨
      (finrank ℚ S.toSubmodule = 2 * finrank ℚ D ∧ ∀ s, a s * finrank ℚ D = d*n) := by
  letI := modelAction A B iso
  have pos : 0 < finrank ℚ D := Module.finrank_pos
  letI : NeZero n := ⟨by intro h; simp [hd,h] at pos⟩
  obtain ⟨act,hact,fixed,fin⟩ := sigmaModelAction A B iso (ff A) R inc hinc
  have compat := sigmaBaseIntertwine A B iso C good R W a T ρ hT deriv inc hinc
  refine sigmaPeriodDichotomy a T ρ.toRingHom (inc.comp R.symm.toAlgHom) W compat hg hd small
    period e he nat act fixed fin (sigma_regular L p ff polar A) ?_
  exact sigmaGaloisTransport a T ρ.toRingHom (inc.comp R.symm.toAlgHom) W compat act fixed
    (sigmaGaloisDerivative A B iso C good ρ.toRingHom deriv act hact)

end Q484.Curve


import Q484.Curve.SigmaSimpleDirect
import Q484.Curve.SigmaSplitActual
import Q484.Curve.SimpleFieldFormula
import Q484.Curve.SigmaFieldInclusion
import Q484.Curve.SigmaContainsBase
import Q484.Curve.SigmaActualRank
import Q484.Curve.ModelSigmaCriterion
import Q484.Curve.SigmaDirectImage
import Q484.Curve.SigmaDirectRank
import Q484.Curve.SigmaGaloisStable
import Q484.Curve.SigmaStableSimple
import Q484.Curve.SigmaBasisDense
import Q484.Curve.SigmaSpaceImage
import Q484.Curve.SigmaBasisCover
import Q484.Curve.SigmaStollCover

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaSimpleField {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] [IsAlgClosed L] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (main : allPlacesAbelianLogarithm) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (log : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C log)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : modelSimple A B iso)
    (positive : 0 < finrank F (lieSpace A.variety A.origin))
    (fg : Module.Finite ℤ ↥(fieldEndRing A F))
    [Module.Finite ℤ B.points]
    (proper : Submodule.span L (log '' ((modelInclusion A B iso).range : Set A.points)) ≠ ⊤) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D) (_ : CharZero D)
      (_ : FiniteDimensional ℚ D) (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D),
    letI := fieldEndBasisModule B F R
    ∃ (m n : ℕ) (σ : Type) (_ : Fintype σ)
      (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
      (v : Fin m → B.points) (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)),
    (∀ i, rationalTensor B.points (v i) = P i) ∧
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
      (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F)),
    (∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩)) ∧
    (d = ∑ s, n * a s) ∧ (finrank ℚ D = Fintype.card σ * n ^ 2) ∧ (∃ s, m*n < a s) ∧
    (∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f)))) ∧
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    (∃ inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F),
      Function.Injective inc ∧
      (∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
        inc (rationalTensor _ (fieldEnd B F f)) =
          rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) ∧
      (inc.comp R.symm.toAlgHom).range ≤ S) ∧
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    ∀ y ∈ U, ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S w i), ∑ i, (x i).val = y := by
  classical
  letI := positive_points A positive
  obtain ⟨D,hD,hA,hz,hfd,⟨R⟩⟩ := simpleFieldAlgebra A B iso (ff A) simple fg
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  obtain ⟨m,v,P,hv⟩ := fieldEndPointBasis B F R
  obtain ⟨n,σ,hσ,⟨W⟩⟩ := division_wedderburn F D
  refine ⟨D,hD,hA,hz,hfd,R,m,n,σ,hσ,W,v,P,hv,?_⟩
  exact sigmaSimpleDirect A B iso R v main C good p hd log hl polar
    (sigma_split_actual L p ff polar) ff simple W P hv proper

end Q484.Curve


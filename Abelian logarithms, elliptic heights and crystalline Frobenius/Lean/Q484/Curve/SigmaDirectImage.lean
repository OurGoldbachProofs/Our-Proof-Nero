import Q484.Curve.SigmaSpaceImage
import Q484.Curve.SigmaBasisCover
import Q484.Curve.SigmaStollCover

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaDirectImage {k F L : Type} [Field k] [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] [IsAlgClosed L] {m d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    {D : Type*} [DivisionRing D] [Algebra ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    (main : allPlacesAbelianLogarithm) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (log : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C log)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i] [IsClosedImmersion i.left],
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (split : ∀ (X Y : AbelianVariety F) (u : X.variety ⟶ Y.variety) [IsMonHom u],
      Function.Surjective (mapPoints X Y u) →
      ∃ (s : Y.variety ⟶ X.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧ s ≫ u = Y.multiplication (t : ℤ))
    (S : Subalgebra ℚ (ℚ ⊗[ℤ] fieldEndRing A F)) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    (∀ (X : AbelianVariety F) (i : X.variety ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ z ∈ subgroupLie X A i C, algebraMap F L ∘ z ∈ Submodule.span L (log '' (Γ : Set A.points))) →
      subgroupPoints X A i = ⊥) →
    (∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      rationalLift log (∑ j, u j • rationalTensor A.points (w j)) ∈
        Submodule.span L (log '' (Γ : Set A.points)) ↔ ∀ j, u j ∈ S) →
    Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L) =
      LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S w)) := by
  letI := fieldEndBasisModule B F R
  let Γ := (modelInclusion A B iso).range
  let w := fun j => modelInclusion A B iso (v j)
  dsimp only
  intro P hv zero test
  symm
  apply sigmaSpaceImage A Γ log S w test
  intro y hy
  obtain ⟨r,t,g,e,he,ht,hg,hu⟩ := sigma_stoll_cover A main C good Γ p hd log hl zero polar split y hy
  exact sigmaBasisCover A B iso R v P hv y g e ht hg hu

end Q484.Curve



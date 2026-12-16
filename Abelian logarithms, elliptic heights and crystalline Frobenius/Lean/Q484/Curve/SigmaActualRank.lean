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
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaActualRank {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] [IsAlgClosed L] {m d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    {D : Type*} [DivisionRing D] [CharZero D] [Algebra ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    (main : allPlacesAbelianLogarithm) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (log : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C log)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (split : ∀ (X Y : AbelianVariety F) (u : X.variety ⟶ Y.variety) [IsMonHom u],
      Function.Surjective (mapPoints X Y u) →
      ∃ (s : Y.variety ⟶ X.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧ s ≫ u = Y.multiplication (t : ℤ))
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : modelSimple A B iso)
    (S : Subalgebra ℚ (ℚ ⊗[ℤ] fieldEndRing A F)) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    Submodule.span L (log '' (Γ : Set A.points)) ≠ ⊤ →
    (∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      rationalLift log (∑ j, u j • rationalTensor A.points (w j)) ∈
        Submodule.span L (log '' (Γ : Set A.points)) ↔ ∀ j, u j ∈ S) →
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    ∀ y ∈ U, ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S w i), ∑ i, (x i).val = y := by
  letI := fieldEndBasisModule B F R
  let Γ := (modelInclusion A B iso).range
  let w := fun j => modelInclusion A B iso (v j)
  let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
  dsimp only
  intro P hv proper test
  have stable := sigmaGaloisStable main A B iso C good p hd log hl
  have zero := sigma_stable_simple A B iso simple p C good Γ log hl proper stable
  have image := sigmaDirectImage A B iso R v main C good p hd log hl
    (fun X Y f _ hc => polar X Y f hc) split S P hv zero test
  have hi : LinearIndependent D (fun i => rationalTensor B.points (v i)) := by
    rw [show (fun i => rationalTensor B.points (v i)) = ⇑P from funext hv]
    exact P.linearIndependent
  obtain ⟨X,π,hπ,⟨lim⟩,z,hz,dense⟩ :=
    modelBasisDense A B iso ff polar (LinearEquiv.refl ℚ _) R
      (fun s x => by
        change s • x = R.symm (R s) • x
        rw [R.symm_apply_apply]) v hi
  exact sigmaDirectRank A S w X π lim z hz dense U image

end Q484.Curve


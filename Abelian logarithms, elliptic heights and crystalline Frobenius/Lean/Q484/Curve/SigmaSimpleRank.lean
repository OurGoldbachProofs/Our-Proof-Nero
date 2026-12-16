import Q484.Curve.SigmaSimpleDichotomy
import Q484.Curve.MordellWeilRanks
import Q484.Curve.SigmaFullSpace
import Q484.Curve.SigmaModelDichotomy
import Q484.Curve.SigmaSimpleField
import Q484.Curve.SigmaRankSaturation
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaSimpleRank {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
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
    {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M] [IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))).map (algebraMap F ℂ) *ᵥ period x)

    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : modelSimple A B iso)
    (fg : Module.Finite ℤ ↥(fieldEndRing A F)) [Module.Finite ℤ B.points]
    (proper : Submodule.span L (log '' ((modelInclusion A B iso).range : Set A.points)) ≠ ⊤) :
    let Γ := (modelInclusion A B iso).range
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    (finrank ℚ U = finrank ℤ B.points ∧ logPreimage Γ log L = divisionSet Γ) ∨
      finrank ℚ U = 2 * finrank ℤ B.points := by
  classical
  have pos : 0 < d := by
    by_contra! h
    haveI : IsEmpty (Fin d) := by rw [Nat.eq_zero_of_le_zero h]; infer_instance
    exact proper (Subsingleton.elim _ _)
  letI := positive_parameter_points A C good pos
  obtain ⟨D,hD,hA,hz,hfd,⟨R⟩⟩ := simpleFieldAlgebra A B iso (ff A) simple fg
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  letI : Module.Finite ℤ ↥(fieldEndRing A F) := fg
  obtain ⟨embedding,hembedding,_⟩ := sigmaFieldInclusion A B iso (ff A)
  haveI : Nontrivial (ℚ ⊗[ℤ] fieldEndRing A F) :=
    Function.Injective.nontrivial (hembedding.comp R.symm.injective)
  obtain ⟨m,v,P,hv⟩ := fieldEndPointBasis B F R
  have rank : finrank ℤ B.points = m * finrank ℚ D := by
    rw [← mordell_weil_rank,(P.equivFun.restrictScalars ℚ).finrank_eq,Module.finrank_pi_fintype]
    simp
  obtain ⟨n,σ,hσ,⟨W⟩⟩ := division_wedderburn F D
  obtain ⟨a,T,ρ,_,_,_,_,_,⟨inc,_,_,_,_,dich⟩,hr,_,_⟩ :=
    sigmaSimpleDichotomy A B iso R v main C good p hd log hl polar period e he natural ff
      simple W P hv proper
  dsimp only
  rw [hr,rank]
  rcases dich with ⟨eq,sat⟩|⟨dim,_⟩
  · have dim : finrank ℚ (inc.comp R.symm.toAlgHom).range.toSubmodule = finrank ℚ D :=
      LinearMap.finrank_range_of_inj (f := (inc.comp R.symm.toAlgHom).toLinearMap)
        (inc.comp R.symm.toAlgHom).injective
    exact Or.inl ⟨by rw [eq,dim],sat⟩
  · exact Or.inr (by rw [dim]; ring)

end Q484.Curve

import Q484.Curve.FieldLieRepresentation
import Q484.Curve.FieldDifferential
import Q484.Curve.MatrixLieSplit
import Q484.Curve.SplitLieMatrix

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
noncomputable section
variable {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F] [IsAlgClosed F]
  {D : Type*} [DivisionRing D] [Algebra ℚ D]
  {n d : ℕ} {σ : Type*} [Fintype σ]

set_option maxHeartbeats 3500000 in
theorem fieldLieSplit (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (hc : A.goodParameters C) (ff : A.MilneFiniteFlat)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F)),
      ∀ (s : σ) (b : Fin (a s)) (g : B.variety ⟶ B.variety) [IsMonHom g],
      (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
          (C.pull (fieldEndLift A B iso g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso g))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) s *
        (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩) := by
  obtain ⟨r,hr⟩ := fieldLieRepresentation A B iso ff
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) R.symm
  let ρ := (fieldDifferential r).comp e.toAlgHom
  letI : FiniteDimensional F (lieSpace A.variety A.origin) :=
    (lieParameterEquiv A C hc).symm.finiteDimensional
  obtain ⟨a,T,hT⟩ := matrixLieSplit W ρ
  refine ⟨a,(lieParameterEquiv A C hc).symm.trans T,?_⟩
  intro s b g hg
  apply splitLieMatrix A C hc a T s b (fieldEndLift A B iso g)
  intro x
  let z := rationalTensor (fieldEndRing B F) (fieldEnd B F g)
  have h := hT s ((1 : F) ⊗ₜ[ℚ] R z) b x
  have he : ρ ((1 : F) ⊗ₜ[ℚ] R z) = factorDifferential A A (fieldEndLift A B iso g) := by
    change fieldDifferential r ((1 : F) ⊗ₜ[ℚ] R.symm (R z)) = _
    rw [R.symm_apply_apply]
    exact (fieldDifferential_apply r (fieldEnd B F g)).trans (hr g)
  rw [he] at h
  exact h

end
end Q484.Curve

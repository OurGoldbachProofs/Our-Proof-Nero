import Q484.Curve.SigmaEndGalois
import Q484.Curve.SigmaEndFiniteOrbit

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option maxHeartbeats 1100000

theorem sigmaModelAction {k F D : Type} [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Countable F]
    [DivisionRing D] [Algebra ℚ D]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (ff : A.MilneFiniteFlat)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F))
    (hinc : ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) = rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) :
    letI := modelAction A B iso
    let E := ℚ ⊗[ℤ] fieldEndRing A F
    ∃ act : (F ≃ₐ[k] F) →* (E ≃ₐ[ℚ] E),
      (∀ (τ : F ≃ₐ[k] F) (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g],
        mapPoints A A g = conjugateAdd τ (mapPoints A A f) →
        act τ (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g)) ∧
      (∀ x, (∀ τ, act τ x = x) ↔ x ∈ (inc.comp R.symm.toAlgHom).range) ∧
      ∀ e, (Set.range fun τ => act τ e).Finite := by
  letI := modelAction A B iso
  obtain ⟨act,hact,fixed⟩ := sigmaEndGalois A B iso ff inc hinc
  refine ⟨act,hact,?_,sigmaEndFiniteOrbit A B iso act hact⟩
  intro x
  rw [fixed x]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨R u,?_⟩
    change inc (R.symm (R u)) = inc u
    rw [R.symm_apply_apply]
  · rintro ⟨t,rfl⟩
    exact ⟨R.symm t,rfl⟩

end Q484.Curve


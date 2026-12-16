import Q484.Curve.SigmaRationalSpan
import Q484.Curve.FieldSigmaRank

namespace Q484.Curve
open Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaSpaceImage {F L : Type} [Field F] [Field L] [CharZero L]
    {m d : ℕ} (A : AbelianVariety F) (Γ : AddSubgroup A.points)
    (log : A.points →+ (Fin d → L))
    (S : Subalgebra ℚ (ℚ ⊗[ℤ] fieldEndRing A F)) (v : Fin m → A.points)
    (test : ∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      rationalLift log (∑ j, u j • rationalTensor A.points (v j)) ∈
        Submodule.span L (log '' (Γ : Set A.points)) ↔ ∀ j, u j ∈ S)
    (cover : ∀ y ∈ logPreimage Γ log L, ∃ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      (∑ i, u i • rationalTensor A.points (v i)) = rationalTensor A.points y) :
    LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v)) =
      Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L) := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    apply (sigmaRationalSpan Γ log _).mpr
    exact (test (fun j => (t j).val)).mpr fun j => (t j).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨u,hu⟩ := cover y hy
    have hm : ∀ j, u j ∈ S := by
      apply (test u).mp
      rw [hu,rationalLift_apply]
      exact hy
    exact ⟨fun j => ⟨u j,hm j⟩,hu⟩

end Q484.Curve



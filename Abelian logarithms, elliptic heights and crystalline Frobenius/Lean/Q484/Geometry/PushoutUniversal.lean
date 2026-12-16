import Q484.Geometry.Rigidity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

/-- For a realization of the identity class, only pushouts from that
particular source and their uniqueness on the vector kernels are needed. -/
theorem universal_of_pushout_classes
    (hc : ∀ x : Γ(A.variety.left, ⊤), ∃ k : K, x = baseConstant A.variety k)
    (E : VectorExtension A)
    (push : ∀ F : VectorExtension A, ∃! u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates,
      ∃ f : arrows E F, arrowKernel f = u) :
    E.universal := by
  apply universal_of_unique_arrows
  intro F
  obtain ⟨u,⟨f,hf⟩,hu⟩ := push F
  refine ⟨f,fun g => ?_⟩
  apply arrowKernel_injective (rigidity_of_constants hc E F)
  exact (hu _ ⟨g,rfl⟩).trans hf.symm

end Q484.Geometry.VectorExtension

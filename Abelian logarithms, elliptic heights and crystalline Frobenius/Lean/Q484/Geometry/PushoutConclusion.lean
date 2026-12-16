import Q484.Geometry.AllPlaces
import Q484.Geometry.BostRigidity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
open VectorExtension
attribute [local instance] VectorExtension.ambientTopology

/-- Only pushouts from one source are required. The uniqueness supplied
here is uniqueness of the linear map on kernels. Rigidity of the arrow
itself is proved by descent and properness. -/
theorem abelianLogarithm_of_unique_pushout
    (push : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (A : AbelianVariety K), ∃ E : VectorExtension A, ∀ F : VectorExtension A,
        ∃! u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates,
          ∃ f : arrows E F, arrowKernel f = u)
    (universal : allPlacesUniversalLogarithm) :
    allPlacesAbelianLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A g D hd
  obtain ⟨E,hpush⟩ := push K A
  have hu := E.universal_of_unique_pushout hpush
  obtain ⟨n,C,_,_,good,_⟩ := E.adapted_chart D hd
  exact E.chart_quotient p D hd (E.cover_open_subgroup p)
    (E.regular_open_subgroup_basis p L C good) (universal K p L dense A E hu).2

end Q484.Geometry


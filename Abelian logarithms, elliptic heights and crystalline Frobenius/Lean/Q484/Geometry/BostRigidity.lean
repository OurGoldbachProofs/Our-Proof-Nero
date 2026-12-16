import Q484.Geometry.PushoutUniversal
import Q484.Geometry.ProperFunctions

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] {A : AbelianVariety K}

theorem rigidity (E F : VectorExtension A) (f g : arrows E F)
    (h : ∀ T v, (E.kernel T v).toMul ≫ f.val = (E.kernel T v).toMul ≫ g.val) :
    f = g :=
  rigidity_of_constants A.global_constant E F f g h

variable [CharZero K]

theorem universal_of_unique_pushout (E : VectorExtension A)
    (push : ∀ F : VectorExtension A, ∃! u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates,
      ∃ f : arrows E F, arrowKernel f = u) :
    E.universal :=
  universal_of_pushout_classes A.global_constant E push

theorem classification_from_extension_classes [IsAlgClosed K] {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∀ (n : ℕ) (c : (Fin d → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c)
    (compat : ∀ (E F : VectorExtension A) (f : arrows E F),
      (arrowKernel f).comp (cl E) = cl F)
    (lift : ∀ (E F : VectorExtension A) (u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates),
      u.comp (cl E) = cl F → ∃ f : arrows E F, arrowKernel f = u)
    : BostClassification A :=
  classification_of_pushouts cl realize compat lift rigidity

end Q484.Geometry.VectorExtension

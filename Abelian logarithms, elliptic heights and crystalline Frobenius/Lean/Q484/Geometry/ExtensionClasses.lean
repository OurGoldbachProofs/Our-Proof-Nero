import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}

namespace VectorExtension

abbrev kernelCoordinates (E : VectorExtension A) := Fin E.degree → K

def arrows (E F : VectorExtension A) :=
  {f : E.total ⟶ F.total // IsMonHom f ∧ f ≫ F.projection = E.projection}

/-- The linear maps of vector kernels that respect extension classes. -/
def classMaps {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (E F : VectorExtension A) :=
  {u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates // u.comp (cl E) = cl F}

theorem unique_classMap_of_equiv {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (E F : VectorExtension A) (e : (Fin d → K) ≃ₗ[K] E.kernelCoordinates)
    (he : cl E = e.toLinearMap) : ∃ u : classMaps cl E F, ∀ v, v = u := by
  refine ⟨⟨(cl F).comp e.symm.toLinearMap, ?_⟩, ?_⟩
  · rw [he]
    apply LinearMap.ext
    intro x
    simp
  · rintro ⟨u,h⟩
    apply Subtype.ext
    change u = (cl F).comp e.symm.toLinearMap
    rw [he] at h
    apply LinearMap.ext
    intro y
    have hy := LinearMap.congr_fun h (e.symm y)
    simpa using hy

end VectorExtension
end
end Q484.Geometry



import Q484.Geometry.KernelField
import Q484.Geometry.KernelExt

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    {E F : VectorExtension A}

def arrowKernel (f : arrows E F) : E.kernelCoordinates →ₗ[K] F.kernelCoordinates :=
  letI : IsMonHom f.val := f.property.1
  E.kernelLinearMap F f.val f.property.2

/-- Rigidity needs to be applied only after checking agreement on the kernel
as a group functor, including on nonreduced test schemes. -/
theorem arrowKernel_injective
    (rigid : ∀ f g : arrows E F, (∀ T v,
      (E.kernel T v).toMul ≫ f.val = (E.kernel T v).toMul ≫ g.val) → f = g) :
    Function.Injective (arrowKernel (E := E) (F := F)) := by
  intro f g h
  letI : IsMonHom f.val := f.property.1
  letI : IsMonHom g.val := g.property.1
  have hfield := E.kernelMap_field_ext F f.val g.val f.property.2 g.property.2 h
  apply rigid
  intro T v
  have hall := E.kernelMap_ext F f.val g.val f.property.2 g.property.2 hfield T
  have eq := congrArg (F.kernel T) (DFunLike.congr_fun hall v)
  rw [E.kernelMap_spec, E.kernelMap_spec] at eq
  exact congrArg Additive.toMul eq

/-- Realization, pushout compatibility, lifting along a matching pushout,
and rigidity give the full arrow correspondence. -/
theorem classification_of_pushouts [IsAlgClosed K] {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∀ (n : ℕ) (c : (Fin d → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c)
    (compat : ∀ (E F : VectorExtension A) (f : arrows E F),
      (arrowKernel f).comp (cl E) = cl F)
    (lift : ∀ (E F : VectorExtension A) (u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates),
      u.comp (cl E) = cl F → ∃ f : arrows E F, arrowKernel f = u)
    (rigid : ∀ (E F : VectorExtension A) (f g : arrows E F), (∀ T v,
      (E.kernel T v).toMul ≫ f.val = (E.kernel T v).toMul ≫ g.val) → f = g) :
    BostClassification A := by
  refine ⟨d, cl, realize, ?_⟩
  intro E F
  let a : arrows E F → classMaps cl E F := fun f => ⟨arrowKernel f, compat E F f⟩
  have bij : Function.Bijective a := by
    constructor
    · intro f g h
      exact arrowKernel_injective (rigid E F) (congrArg Subtype.val h)
    · intro u
      obtain ⟨f,hf⟩ := lift E F u.val u.property
      exact ⟨f, Subtype.ext hf⟩
  refine ⟨Equiv.ofBijective a bij, ?_⟩
  intro f v
  letI : IsMonHom f.val := f.property.1
  exact (E.kernelLinearMap_spec F f.val f.property.2 v).symm

end
end Q484.Geometry.VectorExtension

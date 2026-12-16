import Q484.Geometry.ExtensionClasses
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}

namespace VectorExtension

theorem universal_of_unique_arrows (E : VectorExtension A)
    (h : ∀ F : VectorExtension A, ∃ f : arrows E F, ∀ g, g = f) : E.universal := by
  intro F
  obtain ⟨f,hf⟩ := h F
  have hm : IsMonHom f.val := f.property.1
  refine ⟨f.val, ⟨f.property.2, ?_⟩, ?_⟩
  · intro T x y
    exact MonObj.mul_comp x.toMul y.toMul f.val
  · intro g hg
    exact congrArg (fun u : arrows E F => u.val)
      (hf ⟨g,isMonHom_of_additive g hg.2,hg.1⟩)

def kernelPoint (E : VectorExtension A) (x : E.kernelCoordinates) : E.points :=
  E.kernel (fieldSource K) (fun i => (Scheme.ΓSpecIso (.of K)).inv (x i))

/-- Coordinate form of the extension classification used in Bost §5.2.3,
(5.7)–(5.9). The coordinate space of dimension d models H¹(A,O)ᵛ.
Realization is up to a change of kernel basis. The arrow correspondence
uses naturality of pushout and rigidity of extensions with fixed ends. -/
def BostClassification (A : AbelianVariety K) : Prop :=
  ∃ (d : ℕ) (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates),
    (∀ (n : ℕ) (c : (Fin d → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c) ∧
    ∀ E F : VectorExtension A, ∃ a : arrows E F ≃ classMaps cl E F,
      ∀ (f : arrows E F) (x : E.kernelCoordinates),
        (E.kernelPoint x).toMul ≫ f.val = (F.kernelPoint ((a f).val x)).toMul

theorem exists_universal_of_classification (h : BostClassification A) :
    ∃ E : VectorExtension A, E.universal := by
  obtain ⟨d,cl,realize,arrowsClass⟩ := h
  obtain ⟨E,e,he⟩ := realize d LinearMap.id
  have hid : cl E = e.toLinearMap := by simpa using he
  refine ⟨E, universal_of_unique_arrows E ?_⟩
  intro F
  obtain ⟨a,_⟩ := arrowsClass E F
  obtain ⟨u,hu⟩ := unique_classMap_of_equiv cl E F e hid
  refine ⟨a.symm u, fun g => a.injective ?_⟩
  rw [a.apply_symm_apply]
  exact hu _

end VectorExtension
end
end Q484.Geometry


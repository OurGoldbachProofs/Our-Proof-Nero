import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry
noncomputable section
universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    (L : Type u) [Field L] [Algebra K L]

def sectionScalar (a : Γ(A.left, ⊤)) (x : Over.mk (fieldSpecMap K L) ⟶ A) : L :=
  (Scheme.ΓSpecIso (.of L)).hom (x.left.appTop a)

attribute [local instance] fieldPointTopology

theorem sectionScalar_continuous [TopologicalSpace L] (a : Γ(A.left, ⊤)) :
    Continuous (sectionScalar A L a) := by
  apply continuous_def.mpr
  intro V hV
  convert fieldPoint_isOpen (A := A) (L := L) ⊤ a V hV using 1
  ext x
  have h (hx : x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens)) :
      sectionValue ⊤ a x.left hx = sectionScalar A L a x := by
    unfold sectionValue sectionScalar
    have happ : x.left.appLE ⊤ ⊤ (show ⊤ ≤ x.left ⁻¹ᵁ ⊤ from le_rfl) = x.left.appTop :=
      Scheme.Hom.appLE_eq_app x.left (U := ⊤)
    rw [happ]
  change sectionScalar A L a x ∈ V ↔ ∃ hx, sectionValue ⊤ a x.left hx ∈ V
  exact ⟨fun hx => ⟨trivial, (h trivial).symm ▸ hx⟩,
    fun ⟨hy,hx⟩ => (h hy) ▸ hx⟩

variable {A} {B : Over (Spec (.of K))}

theorem sectionScalar_pull (f : A ⟶ B) (a : Γ(B.left, ⊤))
    (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    sectionScalar A L (f.left.appTop a) x = sectionScalar B L a (x ≫ f) := rfl

theorem sectionScalar_comp (f : A ⟶ B) (a : Γ(B.left, ⊤)) :
    sectionScalar A L (f.left.appTop a) =
      sectionScalar B L a ∘ fun x : Over.mk (fieldSpecMap K L) ⟶ A => x ≫ f := rfl

end
end Q484.Geometry


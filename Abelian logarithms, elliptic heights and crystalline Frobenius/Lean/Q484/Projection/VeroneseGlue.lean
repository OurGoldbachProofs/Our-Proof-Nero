import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Projection.Veronese

universe u v

variable {X Y S : Scheme.{u}} {ι : Type v} (U : ι → X.Opens) (hU : iSup U = ⊤)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

include hU

/-- Compatibility tested on all schemes gives a morphism on the whole source. -/
theorem glue (f : ∀ i, (U i).toScheme ⟶ Y)
    (h : ∀ i j (T : Scheme.{u}) (t : T ⟶ (U i).toScheme) (u : T ⟶ (U j).toScheme),
      t ≫ (U i).ι = u ≫ (U j).ι → t ≫ f i = u ≫ f j) :
    ∃ f₀ : X ⟶ Y, ∀ i, (U i).ι ≫ f₀ = f i := by
  let D := X.openCoverOfIsOpenCover U hU
  have ok : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ f i =
      pullback.snd (U i).ι (U j).ι ≫ f j :=
    fun i j => h i j _ _ _ pullback.condition
  exact ⟨D.glueMorphisms f ok, fun i => D.ι_glueMorphisms f ok i⟩

theorem preimage_eq (f₀ : X ⟶ Y) (V : Y.Opens) (W : X.Opens)
    (h : ∀ i, (U i).ι ⁻¹ᵁ W = ((U i).ι ≫ f₀) ⁻¹ᵁ V) :
    W = f₀ ⁻¹ᵁ V := by
  ext x
  have hx : x ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact SetLike.ext_iff.mp (h i) (⟨x, hi⟩ : U i)

theorem hom_ext (f g : X ⟶ S) (h : ∀ i, (U i).ι ≫ f = (U i).ι ≫ g) :
    f = g := by
  apply (X.openCoverOfIsOpenCover U hU).hom_ext
  exact h

end Q484.Projection.Veronese

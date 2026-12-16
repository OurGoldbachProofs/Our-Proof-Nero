import Q484.Readout.ChartOrbit
import Q484.Readout.SectionFlow
import Q484.Readout.RowHeightEquiv

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)

def archPoints (ψ : L →ₐ[K] ℂ) : fieldRows E.total L →+ fieldRows E.total ℂ :=
  restrictPoints E.total (embeddingArrow ψ)

theorem archPoints_injective (ψ : L →ₐ[K] ℂ) : Function.Injective (archPoints E ψ) := by
  letI : Algebra L ℂ := ψ.toRingHom.toAlgebra
  haveI : Epi (embeddingArrow ψ).left := fieldSpecMap_epi L ℂ
  exact restrictPoints_injective E.total (embeddingArrow ψ)

theorem archPoints_restrict (ψ : L →ₐ[K] ℂ) (P : E.points) :
    archPoints E ψ (restrictPoints E.total (fieldPointArrow K L) P) =
      restrictPoints E.total (fieldPointArrow K ℂ) P := by
  have h : embeddingArrow ψ ≫ fieldPointArrow K L = fieldPointArrow K ℂ := by
    apply Over.OverMorphism.ext
    exact Over.w (embeddingArrow ψ)
  change Additive.ofMul (embeddingArrow ψ ≫ fieldPointArrow K L ≫ P.toMul) =
    Additive.ofMul (fieldPointArrow K ℂ ≫ P.toMul)
  rw [← Category.assoc, h]

variable {E} {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)

theorem archPoints_section (ψ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (u : ρ) :
    sectionAt C (C.coord u) (archPoints E ψ x) =
      ψ.toRingHom (sectionValue C.U (C.coord u) x.toMul.left hx) := by
  rw [archPoints, sectionAt, dite_eq_left (chartOrbit_mem C ψ x hx)]
  exact sectionValue_embedding ψ.toRingHom C.U (C.coord u) x.toMul.left hx

theorem archRowHeight {n N : ℕ} [NeZero N] (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (x : FullGrid (Fin n) N) (ψ : L →ₐ[K] ℂ) {W : ℝ} (hW : 2 ≤ W)
    (hb : ∀ j u, ‖sectionAt C (C.coord u) (archPoints E ψ (gridBlock Q label x j))‖ ≤ W) :
    rowHeight C Q label x ψ.toRingHom ≤ W := by
  refine rowHeight_le C Q label x ψ.toRingHom hW ?_
  intro h j u
  rw [← archPoints_section C ψ _ (h j) u]
  exact hb j u

end
end Q484.Readout

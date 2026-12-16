import Q484.Main.ReceivingBlocks
import Q484.Readout.ChartKeep
import Q484.Readout.ChartOrbit

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main

variable {K D L : Type} [Field K] [Field D] [Algebra K D]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ}
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) {B : ℝ}

theorem row_section (σ : D →ₐ[K] L) (y : fieldRows E.total D)
    (h : rowBound E C.U C.coord B (receivingPoints E σ y)) :
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum D) ∈ C.U,
      ∀ j, ‖σ (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ B := by
  obtain ⟨hx,hb⟩ := h
  have hy : y.toMul.left (⊥ : PrimeSpectrum D) ∈ C.U := by
    change y.toMul.left ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ∈ C.U at hx
    rw [show (Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L) =
      (⊥ : PrimeSpectrum D) from Subsingleton.elim _ _] at hx
    exact hx
  refine ⟨hy,fun j => ?_⟩
  change ‖σ.toRingHom (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ B
  rw [← sectionValue_embedding σ.toRingHom C.U (C.coord j) y.toMul.left hy]
  exact hb j

theorem grid_sections [NeZero N] (σ : D →ₐ[K] L) (Q : fieldRows E.total D)
    (label : (Fin n → ZMod N) →+ fieldRows E.total D) (x : FullGrid (Fin n) N)
    (h : ∀ j, rowBound E C.U C.coord B (receivingPoints E σ (gridBlock Q label x j))) :
    ∃ hx : chartKeep C Q label x, ∀ j u,
      ‖σ (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ B := by
  choose hx bound using fun j => row_section C σ (gridBlock Q label x j) (h j)
  exact ⟨hx,bound⟩

end Q484.Main


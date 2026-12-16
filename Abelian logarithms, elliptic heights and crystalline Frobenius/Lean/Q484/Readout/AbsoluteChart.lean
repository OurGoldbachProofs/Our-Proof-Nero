import Q484.Readout.GridChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry MvPolynomial
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A}
  {I ρ : Type} [Fintype ρ] {N : ℕ}
  {o : fieldSource K ⟶ E.total} (C : RegularChart E.total o ρ)

/-- The complex chart is evaluated along the given absolute embedding,
with no ambient choice of a complex embedding of the base field. -/
def absoluteBlockCoordinates (σ : L →+* ℂ) (s : ℂ) (y : Option I → fieldRows E.total L)
    (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    Unit ⊕ (Option I × ρ) → ℂ
  | .inl _ => s
  | .inr (j, a) => sectionValue C.U (C.coord a)
      (Spec.map (CommRingCat.ofHom σ) ≫ (y j).toMul.left)
      (embedding_mem σ C.U (y j).toMul.left (hy j))

theorem absoluteBlockCoordinates_map (σ : L →+* ℂ) (s : L) (y : Option I → fieldRows E.total L)
    (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    absoluteBlockCoordinates C σ (σ s) y hy = σ ∘ gridChartCoordinates C s y hy := by
  funext a
  rcases a with _ | ⟨j,i⟩
  · rfl
  · exact sectionValue_embedding σ C.U (C.coord i) (y j).toMul.left (hy j)

theorem absoluteGridChart_eval (σ : L →+* ℂ) (Q : fieldRows E.total L)
    (label : (I → ZMod N) →+ fieldRows E.total L) (x : FullGrid I N)
    (hx : ∀ j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (q : MvPolynomial (Unit ⊕ (Option I × ρ)) L) :
    σ (eval (gridChartCoordinates C ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx) q) =
      eval (absoluteBlockCoordinates C σ ((x.1.val : ℂ) / (N : ℂ)) (gridBlock Q label x) hx)
        (MvPolynomial.map σ q) := by
  have h := absoluteBlockCoordinates_map C σ ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx
  rw [map_div₀, map_natCast, map_natCast] at h
  rw [h]
  let v := gridChartCoordinates C ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx
  have he : σ.comp (eval v) = (eval (σ ∘ v)).comp (MvPolynomial.map σ) := by
    ext <;> simp
  exact DFunLike.congr_fun he q

end
end Q484.Readout


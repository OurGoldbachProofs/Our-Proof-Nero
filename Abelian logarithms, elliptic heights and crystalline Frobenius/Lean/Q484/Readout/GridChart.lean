import Q484.Readout.GridTube
import Q484.Readout.ChartOrbit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry MvPolynomial
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  {A : AbelianVariety K} {E : VectorExtension A}
  {I ρ : Type} [Fintype ρ] {N : ℕ}
  {o : fieldSource K ⟶ E.total} (C : RegularChart E.total o ρ)

def gridChartCoordinates (s : L) (y : Option I → fieldRows E.total L)
    (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    Unit ⊕ (Option I × ρ) → L
  | .inl _ => s
  | .inr (j, a) => C.eval (y j).toMul (hy j) a

theorem gridChartCoordinates_map (σ : L →ₐ[K] ℂ) (s : L) (y : Option I → fieldRows E.total L)
    (hy : ∀ j, (y j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    gridChartCoordinates C (σ s) (fun j => restrictPoints E.total (embeddingArrow σ) (y j))
      (fun j => chartOrbit_mem C σ (y j) (hy j)) =
      σ ∘ gridChartCoordinates C s y hy := by
  funext a
  rcases a with _ | ⟨j,i⟩
  · rfl
  · exact chartOrbit_eval C σ (y j) (hy j) i

theorem gridChart_eval (σ : L →ₐ[K] ℂ) (Q : fieldRows E.total L)
    (label : (I → ZMod N) →+ fieldRows E.total L) (x : FullGrid I N)
    (hx : ∀ j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (q : MvPolynomial (Unit ⊕ (Option I × ρ)) L) :
    σ (eval (gridChartCoordinates C ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx) q) =
      eval (gridChartCoordinates C ((x.1.val : ℂ) / (N : ℂ))
        (fun j => restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j))
        (fun j => chartOrbit_mem C σ _ (hx j))) (MvPolynomial.map σ.toRingHom q) := by
  have h := gridChartCoordinates_map C σ ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx
  rw [map_div₀, map_natCast, map_natCast] at h
  rw [h]
  let v := gridChartCoordinates C ((x.1.val : L) / (N : L)) (gridBlock Q label x) hx
  have he : σ.toRingHom.comp (eval v) =
      (eval (σ ∘ v)).comp (MvPolynomial.map σ.toRingHom) := by
    ext <;> simp
  exact DFunLike.congr_fun he q

end
end Q484.Readout


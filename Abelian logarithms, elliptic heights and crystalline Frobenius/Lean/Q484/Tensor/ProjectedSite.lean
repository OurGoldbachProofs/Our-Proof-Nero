import Q484.Tensor.PathValues
import Q484.Tensor.EntryRelabel
import Q484.Criterion.RawSelection
import Q484.Readout.RadixAssembly

namespace Q484.Tensor
open Q484.Criterion Q484.Readout
noncomputable section

variable {F I J U V L Z : Type} [Field F] [NumberField F]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype U] [Fintype V]

def siteProjection (e : U × V → I × J) (u : U) (v : V) :
    EuclideanSpace ℂ (I × J) →L[ℂ] ℂ :=
  EuclideanSpace.proj (e (u,v))

def siteMatrix (M : Matrix I J F) (σ : F →ₐ[ℚ] ℂ) : EuclideanSpace ℂ (I × J) :=
  WithLp.toLp 2 (fun x => σ (M x.1 x.2))

def projectedTensor (t : ℕ) (e : U × V → I × J) (M : Matrix I J F)
    (x : (Fin t → U) × (Fin t → V)) : F :=
  pathTensor M (fun k => (e (x.1 k,x.2 k)).1) (fun k => (e (x.1 k,x.2 k)).2)

theorem projectedTensor_site (t : ℕ) (e : U × V → I × J) (M : Matrix I J F)
    (σ : F →ₐ[ℚ] ℂ) (r : Fin t → U) (c : Fin t → V) :
    σ (projectedTensor t e M (r,c)) =
      ∏ k, siteProjection e (r k) (c k) (siteMatrix M σ) := by
  simp only [projectedTensor, pathTensor, Matrix.of_apply, map_prod]
  rfl

theorem projectedTensor_trace (ξ : F) (t : ℕ) (e : U × V → I × J)
    (W : List (Matrix I I F)) (E : Matrix I J F) :
    rawVector ξ (projectedTensor t e (W.prod * E)) =
      ∑ σ : F →ₐ[ℚ] ℂ, σ ξ • sampleTensorFrob (siteProjection e) t
        (siteMatrix (W.prod * E) σ) :=
  rawVector_sample_sum ξ t _ (siteProjection e) (siteMatrix (W.prod * E))
    (projectedTensor_site t e _)

theorem projectedSample_trace (ξ : F) (t : ℕ) (e : U × V → I × J)
    (W : List (Matrix I I (MvPolynomial Z F))) (E : Matrix I J (MvPolynomial Z F))
    {m : ℕ} (nodes : Z → Fin m → F) (a : Z → Fin m) :
    let M := (W.prod * E).map (MvPolynomial.eval fun z => nodes z (a z))
    rawVector ξ (projectedTensor t e M) =
      ∑ σ : F →ₐ[ℚ] ℂ, σ ξ • sampleTensorFrob (siteProjection e) t (siteMatrix M σ) := by
  intro M
  exact rawVector_sample_sum ξ t _ (siteProjection e) (siteMatrix M)
    (projectedTensor_site t e M)

theorem projectedNetwork [Fintype L] (t : ℕ) (e : U × V → I × J)
    (a : L → MvPolynomial Z ℤ) (T : L → Matrix I J (MvPolynomial Z ℤ))
    (x : Fin t → U × V) :
    networkPower t a (fun l y => T l y.1 y.2) (e ∘ x) =
      ∑ l, a l * pathTensor (T l) (fun k => (e (x k)).1) (fun k => (e (x k)).2) :=
  rfl

theorem projectedStationEntries {s d t : ℕ}
    (e : I × J ≃ ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)))
    (M : Matrix I J F) (x : Q484.Spectral.ChainEntries s d t) :
    projectedTensor t e.symm M ((streamEntries s d t).symm x) =
      pathTensor M ((stationEntries t e).symm x).1 ((stationEntries t e).symm x).2 :=
  rfl

end
end Q484.Tensor


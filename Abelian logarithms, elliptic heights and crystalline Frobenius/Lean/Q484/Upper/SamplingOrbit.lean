import Q484.Upper.ActualSampling
import Q484.Readout.LabelGrid

namespace Q484.Upper
open Q484.Readout Q484.Smooth Q484.Quant Q484.Stopping

variable {σ Λ F : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    {n N m : ℕ} [NeZero N] (full : Finset σ)
    (f : ↥full → (Fin n → Fin N) → F) (hf : Function.Injective (fun i r => f r i))
    (U : Matrix (↥full → Fin m × Λ) (↥full → F) ℂ)
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (hcol : ∀ y i, U y (jointIndex f hf i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H r p) (y r).1)

include hcol in
theorem samplingLabelColumn (y : ↥full → Fin m × Λ) (i : Fin n → Fin N) :
    U y (jointIndex f hf i) =
      ∏ r, fullColumn m (gridLabelA full v r) (gridLabelB full H r)
        (fun j => (i j).val) (y r) :=
  (hcol y i).trans (grid_label_column full m v H y i)

variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra Ω ℂ] [Fintype I] [DecidableEq I] {k : ℕ}

set_option maxHeartbeats 2400000 in
include hcol in
theorem samplingOrbitColumn (L : IntermediateField K Ω) [NumberField L]
    (ζ : L) (hζ : ζ ^ N = 1)
    (hz : towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (ρ : (L ≃ₐ[K] L) →* CoordinateAut I N)
    (g : L ≃ₐ[K] L) (κ : (ZMod N)ˣ) (hg : g ζ = ζ ^ (κ : ZMod N).val)
    (a : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N)
    (w : ↥full → Λ → (Fin k → I) → ZMod N) (T : ↥full → (Fin k → I) → ℂ)
    (lift : Fin k → I → ℤ) (e : Fin n ≃ (Fin k → I))
    (i : Fin n → Fin N)
    (hv : ∀ r j p, v r j p =
      ((κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) I k (ρ g) (w r j))) (e p))
    (hx : ∀ p, ((i p).val : ZMod N) = (orbitProduct ρ κ g a lift (e p) : ZMod N))
    (ht : ∀ r, (∑ p, ((i p).val : ℂ) * H r p) =
      ∑ p, (orbitProduct ρ κ g a lift p : ℂ) * T r p)
    (y : ↥full → Fin m × Λ) :
    U y (jointIndex f hf i) =
      ∏ r : ↥full, orbitEmbedding (towerEmbedding L) g (ζ ^ (frequencyPair a (w r (y r).2)).val) *
        characterJet m (∑ p, (orbitProduct ρ κ g a lift p : ℂ) * T r p) (y r).1 := by
  rw [hcol]
  apply Finset.prod_congr rfl
  intro r _
  have eq := orbit_full_column L ζ hζ hz ρ g κ hg a (w r) (T r) lift m (y r)
  dsimp only at eq
  rw [grid_full_column] at eq
  refine Eq.trans ?_ eq
  rw [ht]
  have hs := e.sum_comp (fun p => (orbitProduct ρ κ g a lift p : ZMod N) *
      ((κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) I k (ρ g) (w r (y r).2))) p)
  simp only [hv, hx, hs]

end Q484.Upper

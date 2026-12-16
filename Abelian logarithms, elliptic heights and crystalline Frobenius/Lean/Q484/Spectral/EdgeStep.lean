import Q484.Spectral.MainWireCost
import Q484.Spectral.CorrectionWireCost
import Q484.Spectral.ActualStep
import Q484.Spectral.EdgeRank

namespace Q484.Spectral
open Real
open scoped Classical

variable {C H : Type} [Fintype C] [Fintype H]

theorem stepCostOfEdges (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (φ : FourTensor (correctionTarget C H) → ℝ)
    (ψ : FourTensor (fun i => Bool × correctionTarget C H i) → ℝ)
    (σ : FourTensor (mainSource C H) → ℝ)
    (τ : ∀ r : ℕ, FourTensor (correctionSource C (Fin r)) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (correctionTarget C H i) (Bool × correctionTarget C H i) ℂ) T,
      φ (contractSites M T) ≤ ψ T)
    (add : ∀ T, ψ (blockTensor T) = ∑ j, φ (T j))
    (left : ∀ (M : ∀ i, Matrix (correctionTarget C H i) (mainSource C H i) ℂ) T,
      φ (contractSites M T) ≤ σ T)
    (right : ∀ r (M : ∀ i, Matrix (correctionTarget C H i) (correctionSource C (Fin r) i) ℂ) T,
      φ (contractSites M T) ≤ τ r T)
    (a U ℓ u c h : ℝ)
    (hU : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hu : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hscale : a ≤ 2 * ℓ)
    (σC : FourTensor (mainSource C Unit) → ℝ) (σH : FourTensor (mainSource Unit H) → ℝ)
    (mul : ∀ T V, σ (mainEdgeProduct T V) = σC T * σH V)
    (hC : σC mainHorizontal ≤ exp (u*c*log 2/a))
    (hH : σH mainInclined ≤ exp (ℓ*h*log 2/a)) (hn : 0 ≤ σH mainInclined)
    (P Q : Matrix C C ℂ → ℝ) (M : ∀ r : ℕ, Matrix (Fin r) (Fin r) ℂ → ℝ)
    (mul3 : ∀ r X Y Z, τ r (threeEdgeProduct X Y Z) = P X * M r Y * Q Z)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (vert₁ : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      P (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (vert₂ : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      Q (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (middle : ∀ (r : ℕ) (d : ℝ), (r : ℝ) ≤ exp d →
      M r (Matrix.of wireEnd) ∈ Set.Icc 0 (exp (ℓ*d/a))) :
    φ (actualStep L A B) ≤ exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) :=
  actualStepCost L A B φ ψ σ τ mono add left right a U ℓ u c h hU hl hu hd hc ha hscale
    (mainWireCost σ σC σH a u ℓ c h mul hC hH hn)
    (correctionWireCost τ P Q M mul3 a U ℓ c h _ hcard
      (edgeRank A B (by linarith only [hU]) hcard haux hA hB) vert₁ vert₂ middle)

end Q484.Spectral

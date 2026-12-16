import Q484.Spectral.MainWireCost
import Q484.Spectral.CorrectionWireCost
import Q484.Spectral.ActualStep
import Q484.Spectral.EdgeRank

import Q484.Spectral.EdgeStep
import Q484.Spectral.NetworkSaving
namespace Q484.Upper
open Q484.Spectral
open Real
open scoped Classical

variable {C H : Type} [Fintype C] [Fintype H]

theorem stationStep {s r : ℕ} (x : ℕ → ℝ) (j : Fin s) (a U c h : ℝ)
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
    (hU : 4 ≤ U) (hc : c ≤ U) (ha : 0 < a)
    (hproj : (U ^ 4)⁻¹ ≤ x (j.rev.val+1) - x j.rev.val)
    (hdiff : x (j.rev.val+1) - x j.rev.val ≤ 1)
    (hscale : a ≤ 2 * stationLength x (U^20)⁻¹ s j.rev.val)
    (hr : (r : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (σC : FourTensor (mainSource C Unit) → ℝ) (σH : FourTensor (mainSource Unit H) → ℝ)
    (mul : ∀ T V, σ (mainEdgeProduct T V) = σC T * σH V)
    (hC : σC mainHorizontal ≤ exp (stationProjection x s j.rev.val*c*log 2/a))
    (hH : σH mainInclined ≤ exp (stationLength x (U^20)⁻¹ s j.rev.val*h*log 2/a)) (hn : 0 ≤ σH mainInclined)
    (P Q : Matrix C C ℂ → ℝ) (M : ∀ r : ℕ, Matrix (Fin r) (Fin r) ℂ → ℝ)
    (mul3 : ∀ r X Y Z, τ r (threeEdgeProduct X Y Z) = P X * M r Y * Q Z)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (vert₁ : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      P (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (vert₂ : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      Q (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (middle : ∀ (r : ℕ) (d : ℝ), (r : ℝ) ≤ exp d →
      M r (Matrix.of wireEnd) ∈ Set.Icc 0 (exp (stationLength x (U^20)⁻¹ s j.rev.val*d/a))) :
    ∀ (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r →
      φ (actualStep L A B) ≤ exp (edgeExpense s x U c h j.rev.val * log 2 / a) := by
  intro L A B hA hB
  have hp : 0 < U := by linarith
  have hmono := sub_nonneg.mp (le_trans (by positivity) hproj)
  obtain ⟨hu,hd⟩ := stationLengthBounds j.rev.isLt hmono hdiff
    (by positivity : 0 ≤ (U^20)⁻¹)
  have hl : (U^4)⁻¹ ≤ stationLength x (U^20)⁻¹ s j.rev.val := by
    refine le_trans ?_ hu
    simpa only [stationProjection, if_neg j.rev.isLt.ne] using hproj
  exact stepCostOfEdges L A B φ ψ σ τ mono add left right a U _ _ c h hU hl hu hd hc ha
    hscale σC σH mul hC hH hn
    P Q M mul3 hcard haux ((Nat.cast_le.mpr hA).trans hr) ((Nat.cast_le.mpr hB).trans hr)
    vert₁ vert₂ middle

end Q484.Upper


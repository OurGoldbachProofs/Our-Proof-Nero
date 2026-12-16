import Q484.Spectral.RepeatedStepCost
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor

import Q484.Upper.RepeatedEdges
import Q484.Spectral.LastFactorCost
namespace Q484.Upper
open Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1000000 in
theorem physicalEdges
    (U : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      U w i.val = U w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ r)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (hs : 0 < s)
    (unit : ((ExtendedSites s → Unit) → ℂ) → ℝ)
    (single : ∀ (A : ∀ i, Matrix (transferInput s d C H i) Unit ℂ) V,
      σ (contractSites A V) ≤ unit V) (norm : unit (fun _ => 1) = 1)
    (τ : Fin s → FourTensor (correctionTarget C H) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ τ j T)
    (lastφ : ((∀ i, lastDim C H (EndIndex s d) i) → ℂ) → ℝ)
    (ψ : ((∀ i, lastDim C H (C × H) i) → ℂ) → ℝ)
    (p : Matrix C C ℂ → ℝ) (q : Matrix H H ℂ → ℝ)
    (lastPlaceBound : ∀ (A : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (lastPlace hs) (lastDim C H (EndIndex s d)) i) ℂ) V,
      σ (contractSites A (incidenceTensor (lastPlace hs) (lastDim C H (EndIndex s d)) V)) ≤ lastφ V)
    (mono : ∀ (A : ∀ i, Matrix (lastDim C H (EndIndex s d) i)
        (lastDim C H (C × H) i) ℂ) V, lastφ (contractSites A V) ≤ ψ V)
    (mul : ∀ A B, ψ (lastProduct A B) = p A * q B)
    (x : ℕ → ℝ) (u c h a : ℝ) (ha : 0 < a)
    (hl : 0 ≤ stationLength x (u^20)⁻¹ s s)
    (hp : p (Matrix.of wireEnd) ∈ Set.Icc 0
      (exp (stationProjection x s s * c * log 2 / a)))
    (hq : q (Matrix.of wireEnd) ∈ Set.Icc 0
      (exp (stationLength x (u^20)⁻¹ s s * h * log 2 / a)))
    (step : ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → τ j (actualStep U A B) ≤ exp (edgeExpense s x u c h j.rev.val * log 2 / a)) :
    let N := fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i
    ∀ j : Fin s ⊕ Bool, σ (chainFactor N R L j) ≤
      exp ((chainAllocation s x u c h).val j * log 2 / a) := by
  intro N
  exact repeatedEdges U B R L bit rank σ unit single norm τ place x u c h a step
    (lastFactorCost hs N R L σ lastφ ψ p q lastPlaceBound mono mul x u c h a ha hl hp hq)

end Q484.Upper

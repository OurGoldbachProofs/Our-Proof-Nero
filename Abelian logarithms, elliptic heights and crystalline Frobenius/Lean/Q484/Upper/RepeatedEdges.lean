import Q484.Spectral.RepeatedStepCost
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor

import Q484.Upper.First
namespace Q484.Upper
open Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1000000 in
theorem repeatedEdges
    (U : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      U w i.val = U w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ r)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (unit : ((ExtendedSites s → Unit) → ℂ) → ℝ)
    (single : ∀ (A : ∀ i, Matrix (transferInput s d C H i) Unit ℂ) V,
      σ (contractSites A V) ≤ unit V) (norm : unit (fun _ => 1) = 1)
    (τ : Fin s → FourTensor (correctionTarget C H) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ τ j T)
    (x : ℕ → ℝ) (u c h a : ℝ)
    (step : ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → τ j (actualStep U A B) ≤ exp (edgeExpense s x u c h j.rev.val * log 2 / a)) :
    let N := fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i
    σ (chainFactor N R L (.inr true)) ≤ exp (edgeExpense s x u c h s * log 2 / a) →
    ∀ j : Fin s ⊕ Bool, σ (chainFactor N R L j) ≤
      exp ((chainAllocation s x u c h).val j * log 2 / a) := by
  intro N last j
  rcases j with j | b
  · exact repeatedStepCost U B R L j (bit j.rev) (fun w => rank w j.rev)
      σ (τ j) (place j) _ (step j)
  · cases b
    · simpa [chainAllocation, factorExpense] using endpointFactorCost N R L σ unit single norm
    · exact last

end Q484.Upper

import Q484.Spectral.RepeatedStepCost
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor

import Q484.Upper.RepeatedEdges
import Q484.Spectral.LastFactorCost
import Q484.Spectral.PolynomialCost
namespace Q484.Upper
open Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1000000 in
theorem polynomialEdges
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (model : ∀ j : Fin s, ∃ (U : Bool → Matrix H H GaussianInt[X])
        (P : Bool → Matrix (C × H) (Fin r) GaussianInt[X])
        (Q : Bool → Matrix (Fin r) (C × H) GaussianInt[X]),
      ∀ w, M w j.rev.val =
        polynomialStep (U (decide (w j.rev = 1))) (P (decide (w j.rev = 1)))
          (Q (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0)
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
    let N := fun w i => (M w i).map (gaussianEval f (l+m) z)
    ∀ j : Fin s ⊕ Bool, σ (chainFactor N R L j) ≤
      exp ((chainAllocation s x u c h).val j * log 2 / a) := by
  intro N j
  rcases j with j | b
  · obtain ⟨U, P, Q, hm⟩ := model j
    exact polynomialCost M R L j U P Q hm f l m z hz σ (τ j) (place j) _ (step j _)
  · cases b
    · simpa [chainAllocation, factorExpense] using endpointFactorCost N R L σ unit single norm
    · exact lastFactorCost hs N R L σ lastφ ψ p q lastPlaceBound mono mul x u c h a ha hl hp hq

end Q484.Upper

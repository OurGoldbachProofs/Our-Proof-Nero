import Q484.Spectral.RepeatedStepCost
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor

namespace Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1000000 in
theorem repeatedChainBound
    (U : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      U w i.val = U w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ r)
    (φ : SiteTensor s d t → ℝ) (χ : ExtendedTensor s d t → ℝ)
    (trivial : ∀ V, χ (extendTensor V) = φ V)
    (ψ : ((∀ i, Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) → ℂ) → ℝ)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (mono : ∀ (P : ∀ i, Matrix (extendedBasis s d t i)
      (Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) ℂ) V,
      χ (contractSites P V) ≤ ψ V)
    (mult : ∀ V : Fin t × (Fin s ⊕ Bool) → ((∀ i, transferInput s d C H i) → ℂ),
      ψ (siteProduct (d := fun _ => transferInput s d C H) V) = ∏ j, σ (V j))
    (hn : ∀ V, 0 ≤ σ V)
    (unit : ((ExtendedSites s → Unit) → ℂ) → ℝ)
    (single : ∀ (A : ∀ i, Matrix (transferInput s d C H i) Unit ℂ) V,
      σ (contractSites A V) ≤ unit V) (norm : unit (fun _ => 1) = 1)
    (τ : Fin s → FourTensor (correctionTarget C H) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ τ j T)
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (step : ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → τ j (actualStep U A B) ≤ exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) :
    let N := fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i
    σ (chainFactor N R L (.inr true)) ≤ exp (cost s * log 2 / a) →
    φ (chainOutput N R L) ≤ exp ((w - t * γ / 2) * log 2 / a) := by
  intro N last
  refine chainBound N R L φ χ trivial ψ σ mono mult cost a w γ ha (fun _ => hn _)
    (endpointFactorCost N R L σ unit single norm) last ?_ saving
  intro j
  exact repeatedStepCost U B R L j (bit j.rev) (fun w => rank w j.rev)
    σ (τ j) (place j) _ (step j)

end Q484.Spectral

import Q484.Spectral.PolynomialCost
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor

namespace Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1000000 in
theorem polynomialChainBound
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (model : ∀ j : Fin s, ∃ (U : Bool → Matrix H H GaussianInt[X])
        (P : Bool → Matrix (C × H) (Fin r) GaussianInt[X])
        (Q : Bool → Matrix (Fin r) (C × H) GaussianInt[X]),
      ∀ w, M w j.rev.val =
        polynomialStep (U (decide (w j.rev = 1))) (P (decide (w j.rev = 1)))
          (Q (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0)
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
    let N := fun u i => (M u i).map (gaussianEval f (l+m) z)
    σ (chainFactor N R L (.inr true)) ≤ exp (cost s * log 2 / a) →
    φ (chainOutput N R L) ≤ exp ((w - t * γ / 2) * log 2 / a) := by
  intro N last
  refine chainBound N R L φ χ trivial ψ σ mono mult cost a w γ ha (fun _ => hn _)
    (endpointFactorCost N R L σ unit single norm) last ?_ saving
  intro j
  obtain ⟨U, P, Q, hm⟩ := model j
  exact polynomialCost M R L j U P Q hm f l m z hz σ (τ j) (place j) _ (step j _)

end Q484.Spectral

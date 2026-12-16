import Q484.Spectral.SignedAssignedBound
import Q484.Spectral.RepeatedChainBound

namespace Q484.Spectral
open Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1800000 in
theorem signedRepeatedBound {ρ : ℕ} (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (restrict : ∀ (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V, φ (contractSites A V) ≤ φ V)
    (q : GaussianInt[X]) (N left right l m : ℕ) (b : Bool) (z : ℂ) (hz : z ≠ 0)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H GaussianInt[X])
    (P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ P w i.val = P w' i.val ∧ Q w i.val = Q w' i.val)
    (χe : ExtendedTensor s d t → ℝ)
    (trivial : ∀ V, χe (extendTensor V) = φ V)
    (ψe : ((∀ i, Fin t × (Fin s ⊕ Bool) → transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ) → ℝ)
    (σ : ((∀ i, transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ) → ℝ)
    (monoE : ∀ (P : ∀ i, Matrix (extendedBasis s d t i)
      (Fin t × (Fin s ⊕ Bool) → transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) ℂ) V,
      χe (contractSites P V) ≤ ψe V)
    (multE : ∀ V : Fin t × (Fin s ⊕ Bool) → ((∀ i, transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ),
      ψe (siteProduct (d := fun _ => transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) V) = ∏ j, σ (V j))
    (hnE : ∀ V, 0 ≤ σ V)
    (unit : ((ExtendedSites s → Unit) → ℂ) → ℝ)
    (single : ∀ (A : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) Unit ℂ) V,
      σ (contractSites A V) ≤ unit V) (norm : unit (fun _ => 1) = 1)
    (τ : Fin s → FourTensor (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i)
        (incidenceBasis (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) T)) ≤ τ j T)
    (cost : ℕ → ℝ) 
    (step : ∀ j (U : Bool → Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ) (D B : Matrix ((Fin r × I) × (Fin (packingBound A r s) × H)) ((Fin r × I) × (Fin (packingBound A r s) × H)) ℂ),
      D.rank ≤ ρ → B.rank ≤ ρ → τ j (actualStep U D B) ≤ exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * (∑ i : Fin (s+1), cost i.val) ≤ base)
    (last : ∀ (M : (Fin s → Fin 2) → ℕ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      σ (chainFactor M R' L' (.inr true)) ≤ exp (cost s * log 2 / a)) :
    φ (signedEvaluation (weightedChain q
      (fun w j => assignedPolynomial (c w j) (P w j) (Q w j)) L R) N z b) ≤
      exp (base * log 2 / a) := by
  refine signedAssignedBound hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
    restrict q N left right l m b z hz c P Q R L bit ?_
  intro U B R' L' hbit hrank
  have hsave : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + (0 : ℝ) / 2) ≤ base := by
    simpa only [zero_div, add_zero] using saving
  have h := repeatedChainBound U B R' L' hbit hrank φ χe trivial ψe σ monoE multE hnE
    unit single norm τ place cost a base 0 ha step hsave
    (last (fun w i => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ) (U w i) + B w i) R' L')
  simpa only [mul_zero, zero_div, sub_zero] using h

end Q484.Spectral


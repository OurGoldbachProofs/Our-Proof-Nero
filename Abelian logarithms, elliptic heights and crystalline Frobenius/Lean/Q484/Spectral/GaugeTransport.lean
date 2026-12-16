import Q484.Spectral.ChainAtZero
import Q484.Spectral.GaugeNonzero

namespace Q484.Spectral
open Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem gaugeTransport (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ)
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (bound : ∀ z : ℂ, z ≠ 0 →
      ∀ (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
        (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ)
        (F : ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ →
          Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ),
      (∀ w j, (F j (B w j)).rank = (B w j).rank) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (compressedGauge r s j z (c w j)) + F j (B w j)) R' L') ≤ exp (base * log 2 / a)) :
    φ (chainOutput (fun w j => assignedBlocks (repeatedInput I (c w j)) + B w j) R L) ≤
      exp (base * log 2 / a) := by
  let e := chainPacking (I × H) A r s hr
  let U := paddingMatrix ℂ (e 0) * R
  let V := L * (paddingMatrix ℂ (e s))ᵀ
  rw [← gaugeFamily_zero (t := t) hr c B R L]
  refine chainAtZero ((r-1)^2) a base ha hb φ hn χ ψ mult mono add nonneg scalar
    (gaugeFamily hr c B) U V (fun w j _ => gaugeFamily_degree hr c B w j) ?_
  intro z hz
  obtain ⟨R', L', F, rank, eq⟩ := gaugeFamily_nonzero (t := t) hr c B U V z hz
  rw [eq]
  exact bound z hz R' L' F rank

end Q484.Spectral

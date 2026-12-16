import Q484.Spectral.GaugeTransport
import Q484.Spectral.GaugeNonzero

namespace Q484.Spectral
open Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem gaugeTransportLocal {ρ : ℕ} (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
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
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ ρ)
    (bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)) :
    φ (chainOutput (fun w j => assignedBlocks (repeatedInput I (c w j)) + B w j) R L) ≤
      exp (base * log 2 / a) := by
  refine gaugeTransport hr a base ha hb φ hn χ ψ mult mono add nonneg scalar c B R L ?_
  intro z _ R' L' F hF
  refine bound (fun w j => compressedGauge r s j z (c w j)) (fun w j => F j (B w j))
    R' L' ?_ ?_
  · intro i w w' h
    obtain ⟨hc, hB⟩ := bit i w w' h
    exact ⟨congrArg (compressedGauge r s i.val z) hc, congrArg (F i.val) hB⟩
  · intro w i
    exact (hF w i.val).le.trans (rank w i)

end Q484.Spectral

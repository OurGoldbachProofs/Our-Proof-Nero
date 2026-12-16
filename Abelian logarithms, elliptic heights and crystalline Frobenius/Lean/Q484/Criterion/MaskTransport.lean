import Q484.Spectral.GaugeTransportLocal

namespace Q484.Criterion
open Real Polynomial Q484.Spectral Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem maskTransport {ρ : ℕ} {σ : Type} (z : σ → ℂ) (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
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
    (D : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) σ)
    (P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) σ)
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) σ)
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) σ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) σ)
    (main : ∀ w j, (D w j).map z = assignedBlocks (repeatedInput I (c w j)))
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ P w i.val = P w' i.val ∧ Q w i.val = Q w' i.val)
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
    φ (chainOutput (fun w j => (D w j).map z + (P w j).map z * (Q w j).map z)
      (R.map z) (L.map z)) ≤ exp (base * log 2 / a) := by
  simp only [main]
  refine gaugeTransportLocal (ρ := ρ) hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
    c (fun w j => (P w j).map z * (Q w j).map z) (R.map z) (L.map z) ?_ ?_ bound
  · intro i w w' h
    obtain ⟨hc, hp, hq⟩ := bit i w w' h
    exact ⟨hc, by rw [hp, hq]⟩
  · intro w i
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_card_width ((P w i.val).map z))

end Q484.Criterion

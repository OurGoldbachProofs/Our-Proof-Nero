import Q484.Spectral.GaugeTransportLocal
import Q484.Spectral.AssignedPolynomial

namespace Q484.Spectral
open Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem assignedTransport {ρ : ℕ} (hr : 0 < r) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H GaussianInt[X])
    (P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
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
    φ (chainOutput (fun w j => (assignedPolynomial (c w j) (P w j) (Q w j)).map
      (gaussianEval f (l+m) z)) R L) ≤ exp (base * log 2 / a) := by
  have he (w : Fin s → Fin 2) (j : ℕ) :=
    assignedPolynomial_eval (c w j) (P w j) (Q w j) f l m z hz
  simp_rw [fun w j => (he w j).1]
  refine gaugeTransportLocal (ρ := ρ) hr a base ha hb φ hn χ ψ mult mono add nonneg scalar
    (fun w j i => (c w j i).map (gaussianEval f (l+m) z))
    (fun w j => (P w j * Q w j).map (gaussianEval f (l+m) z)) R L ?_
    (fun w i => (he w i.val).2) bound
  intro i w w' h
  obtain ⟨hc, hp, hq⟩ := bit i w w' h
  rw [hc, hp, hq]
  exact ⟨rfl, rfl⟩

end Q484.Spectral

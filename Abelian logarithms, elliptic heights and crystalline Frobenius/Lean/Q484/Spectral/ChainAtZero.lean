import Q484.Spectral.OrdinaryAtZero
import Q484.Spectral.ComplexChain

namespace Q484.Spectral
open Real Polynomial Q484.Criterion
open scoped Classical

variable {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000 in
theorem chainAtZero (m : ℕ) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*m) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*m) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι ℂ[X])
    (R : Matrix ι (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) ι ℂ)
    (hm : ∀ w j, j < s → entryDegreeLE (M w j) m)
    (bound : ∀ z : ℂ, z ≠ 0 →
      φ (chainOutput (fun w j => (M w j).map (Polynomial.eval z)) R L) ≤
        exp (base * log 2 / a)) :
    φ (chainOutput (fun w j => (M w j).map (Polynomial.eval 0)) R L) ≤
      exp (base * log 2 / a) := by
  rw [← complexChain_eval (t := t) M R L 0]
  refine ordinaryAtZero (d := siteBasis s d t) (t*s*m) a base ha hb φ hn χ ψ mult mono
    add nonneg scalar (complexChain (t := t) M R L) (complexChain_degree M R L m hm) ?_
  intro z hz
  rw [complexChain_eval]
  exact bound z hz

end Q484.Spectral

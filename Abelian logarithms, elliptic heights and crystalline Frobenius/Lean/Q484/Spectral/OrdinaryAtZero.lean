import Q484.Criterion.SpectralPower
import Q484.Criterion.PowerInterpolation

namespace Q484.Spectral
open Real Polynomial Q484.Criterion
open scoped Classical

variable {S : Type} [Fintype S] {d : S → Type} [∀ i, Fintype (d i)]

/-- Apply the extra tensor-power interpolation before taking the supremum
over spectral points. A zero value needs no logarithm. -/
theorem ordinaryAtZero (e : ℕ) (a base : ℝ) (ha : 0 < a) (hb : 0 ≤ base)
    (φ : ((∀ i, d i) → ℂ) → ℝ) (hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → d i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * e + 1) × (Fin n → d i)) → ℂ) → ℝ)
    (mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (mono : ∀ n (A : ∀ i, Matrix (Fin n → d i)
      (Fin (n * e + 1) × (Fin n → d i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (nonneg : ∀ n T, 0 ≤ χ n T)
    (scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (p : (∀ i, d i) → ℂ[X]) (hp : ∀ j, (p j).natDegree ≤ e)
    (bound : ∀ z : ℂ, z ≠ 0 →
      φ (fun j => (p j).eval z) ≤ exp (base * log 2 / a)) :
    φ (fun j => (p j).eval 0) ≤ exp (base * log 2 / a) := by
  have ht := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have equiv (y : ℝ) (hy : 0 ≤ y) :
      y ≤ exp (base * log 2 / a) ↔ a * (log y / log 2) ≤ base := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, Real.log_zero, zero_div, mul_zero]
      exact iff_of_true (exp_pos _).le hb
    rw [← Real.log_le_log_iff h (exp_pos _), Real.log_exp, le_div_iff₀ ha,
      ← mul_div_assoc, div_le_iff₀ ht, mul_comm a]
  apply (equiv _ (hn _)).mpr
  refine costAtZero p e hp (fun T => a * (log (φ T) / log 2)) base (a / log 2)
    (div_nonneg ha.le ht.le) (fun z hz => (equiv _ (hn _)).mp (bound z hz)) ?_
  intro n hpos v c hv he
  exact modelPower n e hpos φ (χ n) (ψ n) (mult n) (mono n) (add n)
    (nonneg n) (scalar n) a base ha hb p v c hv he

end Q484.Spectral

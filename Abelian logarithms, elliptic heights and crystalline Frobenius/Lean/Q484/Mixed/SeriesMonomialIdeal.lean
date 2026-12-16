import Q484.Mixed.SeriesWeight
import Q484.Mixed.SeriesMonomial

namespace Q484.Mixed
open Q484.Smooth Q484.Readout NumberField

variable {K X W : Type} [Field K] [NumberField K] [Fintype X]

theorem seriesMonomial_ideal (d : X →₀ ℕ) (P : X → ℕ → MvPolynomial W K)
    (I J : Ideal (𝓞 K)) (A : ℕ)
    (hb : ∀ i j, j ≤ A → ∀ m,
      IdealClears (I * J ^ j * factorialIdeal j) ((P i j).coeff m))
    (h : ℕ) (hh : h ≤ A) (m : W →₀ ℕ) :
    IdealClears (I ^ d.degree * J ^ h * factorialIdeal h)
      ((seriesMonomial d P h).coeff m) := by
  have ht := seriesProduct_ideal Finset.univ (fun u : Σ i : X, Fin (d i) => P u.1)
    I J A (fun u _ => hb u.1) h hh m
  rw [Finset.card_univ, seriesMonomial_card] at ht
  exact ht

theorem seriesMonomial_layerIdeal {n : ℕ} (d : X →₀ ℕ)
    (B : X → (Fin n → ℕ) → K) (I J : Ideal (𝓞 K))
    (A N : ℕ) (hN : 0 < N) (j : X → ℕ)
    (hb : ∀ i h, h ≤ A → ∀ k : Fin n → ℕ, (∑ l, k l) ≤ h →
      IdealClears (I * J ^ h * factorialIdeal h) (B i k))
    (h : ℕ) (hh : h ≤ A) (m : Fin n →₀ ℕ) :
    IdealClears (I ^ d.degree * (J * Ideal.span {(N : 𝓞 K)}) ^ h * factorialIdeal h)
      ((seriesMonomial d (fun i => layerPolynomial (B i) ((j i : K) / N)) h).coeff m) := by
  have ht := seriesProduct_layerIdeal Finset.univ
    (fun u : Σ i : X, Fin (d i) => B u.1) I J A N hN (fun u => j u.1)
    (fun u _ => hb u.1) h hh m
  rw [Finset.card_univ, seriesMonomial_card] at ht
  exact ht

end Q484.Mixed

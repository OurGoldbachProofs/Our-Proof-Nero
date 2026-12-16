import Q484.Mixed.SeriesMonomial
import Q484.Mixed.SeriesWeight

namespace Q484.Mixed

variable {α V F L : Type*} [Fintype α] [Field F] [NormedField L] [IsUltrametricDist L]

/-- The common denominator weight depends on the layer index, while the
variable-independent factor is raised to the degree of the monomial. -/
theorem seriesMonomial_weight (d : α →₀ ℕ) (P : α → ℕ → MvPolynomial V F)
    (φ : F →+* L) (H : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ i j m, ‖φ ((P i j).coeff m)‖ ≤ H * D ^ j)
    (h : ℕ) (m : V →₀ ℕ) :
    ‖φ ((seriesMonomial d P h).coeff m)‖ ≤ H ^ d.degree * D ^ h := by
  have ht := seriesProduct_weight Finset.univ (fun u : Σ i : α, Fin (d i) => P u.1)
    φ (fun _ => H) hD (fun u _ => hb u.1) h m
  rw [Finset.prod_const, Finset.card_univ, seriesMonomial_card] at ht
  exact ht

end Q484.Mixed

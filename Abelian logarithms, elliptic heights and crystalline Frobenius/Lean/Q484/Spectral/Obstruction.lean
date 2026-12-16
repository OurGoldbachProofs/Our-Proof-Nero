import Mathlib

namespace Q484.Spectral

/-- §13, lines 4900–4927. The second premise is the numerical output
of ATG Theorem 1.1. Its application to the actual arrays is separate. -/
theorem obstruction (w z ρ A B C t γ : ℝ)
    (upper : z ≤ w - t * γ / 2 + C)
    (atg : (1 - ρ) * w - z ≤ ρ * A + B)
    (gap : ρ * (w + A) + B + C < t * γ / 2) : False := by
  linarith only [upper, atg, gap]

/-- Explicit sufficient slack when the normalized error is small and
interpolation costs at most a fixed fraction of the total saving. -/
theorem obstructionOfBounds (w z ρ A B C t γ bound : ℝ)
    (upper : z ≤ w - t * γ / 2 + C)
    (atg : (1 - ρ) * w - z ≤ ρ * A + B)
    (size : 0 ≤ w + A) (err : ρ ≤ bound)
    (small : bound * (w + A) ≤ 1)
    (budget : 1 + B + C < t * γ / 2) : False := by
  apply obstruction w z ρ A B C t γ upper atg
  have h := (mul_le_mul_of_nonneg_right err size).trans small
  linarith only [h, budget]

end Q484.Spectral

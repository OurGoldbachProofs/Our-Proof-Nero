import Q484.HeightGrid.ArchNodes

namespace Q484.HeightGrid
open MvPolynomial
variable {F V : Type} [Field F] [CharZero F]

theorem nodeMass_le (σ : F →ₐ[ℚ] ℂ) (L : ℕ) (hL : 1 ≤ L) (P : MvPolynomial V F)
    {d : ℕ} (hd : P.totalDegree ≤ d) {B : ℝ}
    (hb : ∀ e ∈ P.support, ‖σ (P.coeff e)‖ ≤ B) :
    nodeMass σ L P ≤ (P.support.card : ℝ) * (B * (L : ℝ)^d) := by
  classical
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ ∑ _e ∈ P.support, B * (L : ℝ)^d := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul (hb e he) (pow_le_pow_right₀ hl ((le_totalDegree he).trans hd))
        (by positivity) ((norm_nonneg _).trans (hb e he))
    _ = _ := by simp

end Q484.HeightGrid

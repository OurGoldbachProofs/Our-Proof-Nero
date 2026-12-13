import GapsDenAPI
open Finset Filter
open scoped Classical
namespace Gaps.Density
theorem mass_bound {x a b η l : ℝ} {N y K M : ℕ}
    (hx : 0 < x) (ha : 0 < a) (he : 0 < η) (hl : 0 < l)
    (lower : η*l ≤ (y:ℝ)) (size : x * (y:ℝ)^K ≤ M)
    (loss : b * ((y:ℝ)/l)^(K+1) ≤ x*a/2 * ((y:ℝ)/l)^K) :
    x*a/2 * η^K * N ≤ M * (a*N / l ^ K) - b*N*((y:ℝ)/l)^(K+1) := by
  have r := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg (α:=ℝ) N)
  have s := mul_le_mul_of_nonneg_right size (show 0 ≤ a*N/l^K by positivity)
  have g := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le ((le_div_iff₀ hl).mpr lower) K)
      (show 0 ≤ x*a/2 by positivity)) (Nat.cast_nonneg (α:=ℝ) N)
  simp only [div_pow] at r g ⊢
  have eq : x * (y:ℝ)^K * (a*N / l^K) = 2*(x*a/2*((y:ℝ)^K/l^K)*N) := by ring
  rw [eq] at s
  linarith only [r,s,g]
end Gaps.Density

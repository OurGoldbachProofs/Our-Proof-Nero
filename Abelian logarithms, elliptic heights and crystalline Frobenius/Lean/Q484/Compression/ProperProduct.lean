import Q484.Compression.MultiplyDegree
import Q484.Compression.PolynomialMatrix
import Q484.Compression.MultiDegree

namespace Q484.Compression

variable {I σ : Type*}

theorem polyMul_blockDegree_le (e : I → σ →₀ ℕ) (s : Finset σ) (p : MvPolynomial σ ℂ)
    (i j : I) (h : polyMatrix e (polyMul p) i j ≠ 0) :
    blockDegree s (e j) ≤ blockDegree s (e i) := by
  have he : e j ≤ e i := by
    by_contra hn
    exact h (polyMul_coeff_of_not_le p (e j) (e i) hn)
  exact Finset.sum_le_sum fun x _ => he x

variable [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]

/-- Multiplication cannot send an omitted proper degree back below the cutoff. -/
theorem properProjection_polyMul (e : I → σ →₀ ℕ) (full : Finset σ) (J : ℕ)
    (p : MvPolynomial σ ℂ) :
    let P : Matrix I I ℂ := properProjection (fun i => blockDegree fullᶜ (e i)) J
    let M := polyMatrix e (polyMul p)
    P * M = P * M * P := by
  intro P M
  ext i j
  simp only [P, properProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : blockDegree fullᶜ (e i) < J
  · by_cases hj : blockDegree fullᶜ (e j) < J
    · simp [hj]
    · have hz : M i j = 0 := by
        by_contra hn
        exact hj ((polyMul_blockDegree_le e fullᶜ p i j hn).trans_lt hi)
      simp [hz]
  · simp [hi]

end Q484.Compression

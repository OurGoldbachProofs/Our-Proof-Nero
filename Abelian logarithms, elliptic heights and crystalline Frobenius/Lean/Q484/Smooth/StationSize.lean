import Mathlib

namespace Q484.Smooth

/-- Archimedean estimate for the station of stationDen, including its
    single correction in the original bases. -/
theorem stationSize {K T I J : Type*} [CommRing K] {a B C : ℝ}
    (τ : K →+* ℂ) (s : Finset T) (v : T → K) (A : T → Matrix I J K)
    (E : Matrix I J K) (hv : ∀ k ∈ s, ‖τ (v k)‖ ≤ a)
    (ha : ∀ k ∈ s, ∀ i j, ‖τ (A k i j)‖ ≤ B)
    (hc : ∀ i j, ‖τ (E i j)‖ ≤ C) (i : I) (j : J) :
    ‖τ (((∑ k ∈ s, v k • A k) + E) i j)‖ ≤ (s.card : ℝ) * (a * B) + C := by
  rw [Matrix.add_apply, Matrix.sum_apply, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) (hc i j))
  calc
    _ ≤ ∑ _k ∈ s, a * B := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
      exact mul_le_mul (hv k hk) (ha k hk i j) (norm_nonneg _)
        ((norm_nonneg _).trans (hv k hk))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Q484.Smooth

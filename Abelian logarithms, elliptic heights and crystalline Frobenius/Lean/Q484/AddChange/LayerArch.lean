import Q484.AddChange.LayerCoeff

namespace Q484.AddChange
open Q484.Mixed

theorem layerArch {L : Type} [Field L] {n : ℕ}
    (B : (Fin n → ℕ) → L) (ψ : L →+* ℂ) (H : ℝ) (J N : ℕ) (hN : 0 < N)
    (hb : ∀ k, (∑ i, k i) ≤ J → ‖ψ (B k)‖ ≤ Real.exp H)
    (j h : ℕ) (e : Fin n →₀ ℕ) (hj : j ≤ N) (hh : h ≤ J) :
    ‖ψ ((layerPolynomial B ((j : L) / N) h).coeff e)‖ ≤ Real.exp H := by
  rcases layerCoeff B ((j : L) / N) h e with hz | ⟨k, hk, he⟩
  · rw [hz, map_zero, norm_zero]
    exact (Real.exp_pos H).le
  · have hq : ‖ψ ((j : L) / N)‖ ≤ 1 := by
      rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      exact (div_le_one (by positivity : 0 < (N : ℝ))).mpr (by exact_mod_cast hj)
    rw [he, map_mul, map_pow, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hq)).trans (hb k (hk.le.trans hh))

end Q484.AddChange

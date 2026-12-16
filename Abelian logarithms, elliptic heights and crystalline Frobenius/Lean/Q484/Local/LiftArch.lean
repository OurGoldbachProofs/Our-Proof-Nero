import Q484.Local.GlobalLift

namespace Q484.Local

/-- §3.4, lines 1009–1012. Apply to the two archimedean clauses of
global_scaled_lift. The exact bound retains both divisions and allows
empty inner dimension. -/
theorem lift_arch_entries {K V I : Type*} [Field K] [NumberField K]
    {H : V → Type*} [∀ v, Fintype (H v)]
    (p e u : ℕ) (disc : ℝ)
    (L : ∀ v, Matrix I (H v) K) (M : ∀ v, Matrix (H v) I K)
    (hl : ∀ v i k, ∀ σ : K →+* ℂ, ‖σ (L v i k)‖ ≤ Real.exp disc * (p : ℝ) ^ u)
    (hm : ∀ v k j, ∀ σ : K →+* ℂ, ‖σ (M v k j)‖ ≤ Real.exp disc * (p : ℝ) ^ u)
    (v : V) (i j : I) (σ : K →+* ℂ) :
    ‖σ (∑ k, L v i k / (p : K) ^ e * (M v k j / (p : K) ^ e))‖ ≤
      (Fintype.card (H v) : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2 := by
  have bound (x : K) (hx : ‖σ x‖ ≤ Real.exp disc * (p : ℝ) ^ u) :
      ‖σ (x / (p : K) ^ e)‖ ≤ Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e := by
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hx (by positivity)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : H v, (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [map_mul, norm_mul, sq]
      exact mul_le_mul (bound _ (hl v i k σ)) (bound _ (hm v k j σ))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Q484.Local

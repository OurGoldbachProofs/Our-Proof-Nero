import Q484.Arch.JointHeight

namespace Q484.Readout
open Q484.Arch

variable {F ι : Type*} [Field F] {d D J : ℕ} {W r : ℝ}

/-- Cauchy bound at any chosen embedding, uniform in the indicated
monomial and jet degree ranges. -/
theorem chartSeries_bound (τ : F →+* ℂ)
    (G : (ι →₀ ℕ) → (Fin d → ℕ) → F) (z : (Fin d → ℂ) → ι → ℂ)
    (hW : 1 ≤ W) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : ∀ v : Fin d → ℂ, (∀ i, ‖v i‖ = 1) → ∀ i, ‖z v i‖ ≤ W)
    (j : ι →₀ ℕ) (hj : (∑ i ∈ j.support, j i) ≤ D)
    (hs : ∀ v : Fin d → ℂ, (∀ i, ‖v i‖ = 1) →
      HasSum (fun k => τ (G j k) * (r : ℂ) ^ (∑ i, k i) * ∏ i, v i ^ k i)
        (∏ i ∈ j.support, z v i ^ j i))
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖τ (G j k)‖ ≤ W ^ D / r ^ J := by
  have hb (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
      ‖∏ i ∈ j.support, z v i ^ j i‖ ≤ W ^ D := by
    rw [norm_prod]
    refine le_trans ?_ (pow_le_pow_right₀ hW hj)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz v hv i) _
  have hc : Summable (fun l => ‖τ (G j l) * (r : ℂ) ^ (∑ i, l i)‖) := by
    simpa using (hs (fun _ => 1) (by simp)).summable.norm
  have he := polycircle_series_coeff_le (fun l => τ (G j l) * (r : ℂ) ^ (∑ i, l i))
    k (fun v => ∏ i ∈ j.support, z v i ^ j i) hc hs hb
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hk)
    (norm_nonneg _)).trans he

end Q484.Readout

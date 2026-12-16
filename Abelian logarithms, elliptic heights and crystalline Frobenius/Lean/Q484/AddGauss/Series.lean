import Q484.Readout.GeometricJet

namespace Q484.AddGauss

variable {K : Type} [NontriviallyNormedField K] {d : ℕ}

theorem series_term_bound (a : (Fin d → ℕ) → K) {δ s : ℝ} (hδ : 0 < δ)
    (ha : ∀ n, ‖a n‖ * δ ^ (∑ i, n i) ≤ s) (z : Fin d → K) (n : Fin d → ℕ) :
    ‖a n * ∏ i, z i ^ n i‖ ≤ s * (‖z‖ / δ) ^ (∑ i, n i) := by
  rw [norm_mul, norm_prod]
  calc
    _ ≤ ‖a n‖ * ∏ i, ‖z‖ ^ n i := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
    _ = (‖a n‖ * δ ^ (∑ i, n i)) * (‖z‖ / δ) ^ (∑ i, n i) := by
      rw [Finset.prod_pow_eq_pow_sum, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha n) (by positivity)

theorem summable_norm_series (a : (Fin d → ℕ) → K) {δ s : ℝ} (hδ : 0 < δ)
    (ha : ∀ n, ‖a n‖ * δ ^ (∑ i, n i) ≤ s) (z : Fin d → K) (hz : ‖z‖ < δ) :
    Summable (fun n => ‖a n * ∏ i, z i ^ n i‖) := by
  have hs := Q484.Readout.geometricJet_summable d (div_nonneg (norm_nonneg z) hδ.le)
    ((div_lt_one hδ).mpr hz)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (series_term_bound a hδ ha z) (hs.mul_left s)

theorem tsum_fin_cons [CompleteSpace K] (f : (Fin (d+1) → ℕ) → K) (hf : Summable f) :
    (∑' n, f n) = ∑' k : ℕ, ∑' n : Fin d → ℕ, f (Fin.cons k n) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
  exact (e.tsum_eq f).symm.trans (e.summable_iff.mpr hf).tsum_prod

end Q484.AddGauss

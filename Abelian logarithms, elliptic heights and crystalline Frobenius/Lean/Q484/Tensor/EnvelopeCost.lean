import Q484.Local.CoefficientHeight
import Q484.Smooth.IdealNorm

namespace Q484.Tensor

open NumberField IsDedekindDomain Q484.Local Q484.Smooth

variable {K : Type*} [Field K] [NumberField K]

theorem envelope_sum_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K) → FinitePlace K) (hv : Function.Injective v)
    (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) {H : ℝ}
    (ha : ∀ w, 0 ≤ a w) (hc : ∀ s, coefficientCost s f a ≤ H) :
    ∑ p ∈ S, f (v p) ≤ H * (Module.finrank ℚ K : ℝ) := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have hcost := hc (S.map ⟨v, hv⟩)
  unfold coefficientCost at hcost
  rw [Finset.sum_map] at hcost
  apply (div_le_iff₀ hd).mp
  rw [Finset.sum_div]
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ =>
    mul_nonneg (by positivity) (ha w))) hcost

theorem envelope_cost (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (v : HeightOneSpectrum (𝓞 K) → FinitePlace K) (hv : Function.Injective v)
    (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ) {H : ℝ}
    (ha : ∀ w, 0 ≤ a w) (hc : ∀ s, coefficientCost s f a ≤ H)
    (h : ∀ p ∈ S, (n p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (v p)) :
    normalizedLogNorm (∏ p ∈ S, p.asIdeal ^ n p) ≤ H := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have hn : ∀ p ∈ S, (Ideal.absNorm (p.asIdeal ^ n p) : ℝ) ≠ 0 := by
    intro p _
    exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero _ p.ne_bot))
  unfold normalizedLogNorm
  rw [map_prod, Nat.cast_prod, Real.log_prod hn, div_le_iff₀ hd]
  refine le_trans ?_ (envelope_sum_le S v hv f a ha hc)
  refine Finset.sum_le_sum fun p hp => ?_
  rw [map_pow, Nat.cast_pow, Real.log_pow]
  exact h p hp

end Q484.Tensor

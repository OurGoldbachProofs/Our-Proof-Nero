import Q473Plus.Exact.WeightUniformOperator
import Q473Plus.Exact.WeightUniformRadius

namespace Q473Plus.Exact.Words
open NormedSpace
open scoped NNReal ENNReal

theorem weightOperator_norm (p n : ℕ) [Fact p.Prime] (M : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖weightOperator p n M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
  intro i
  have bound (s : Finset (Fin n)) : ‖∑ j ∈ s, (M i j : ℚ_[p]) * X j‖ ≤ ‖X‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      refine max_le ?_ ih
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (M i j).property).trans (norm_le_pi_norm X j)
  exact bound Finset.univ

theorem weightOperator_small (p n : ℕ) [Fact p.Prime] (M : Matrix (Fin n) (Fin n) ℤ_[p]) :
    weightOperator p n ((p : ℤ_[p])^2 • M) ∈
      Metric.eball (0 : WeightEnd p n) (expSeries ℚ_[p] (WeightEnd p n)).radius := by
  have scale : weightOperator p n ((p : ℤ_[p])^2 • M) =
      (p : ℚ_[p])^2 • weightOperator p n M := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p], map_nsmul, ← Nat.cast_pow]
    exact (Nat.cast_smul_eq_nsmul ℚ_[p] (p^2) (weightOperator p n M)).symm
  have b : ‖weightOperator p n ((p : ℤ_[p])^2 • M)‖ < (p : ℝ)⁻¹ := by
    rw [scale,norm_smul,norm_pow,← Padic.norm_p (p := p)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (weightOperator_norm p n M)) ?_
    rw [pow_two]
    apply mul_lt_of_lt_one_right _ Padic.norm_p_lt_one
    rw [Padic.norm_p]
    have hp := (Fact.out : p.Prime).pos
    positivity
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  refine lt_of_lt_of_le ?_ (weight_radius p (WeightEnd p n))
  have hb : ‖weightOperator p n ((p : ℤ_[p])^2 • M)‖₊ < (p : ℝ≥0)⁻¹ := by
    apply NNReal.coe_lt_coe.mp
    simpa using b
  have hc := ENNReal.coe_lt_coe.mpr hb
  rw [← ENNReal.ofReal_coe_nnreal] at hc
  exact hc

end Q473Plus.Exact.Words


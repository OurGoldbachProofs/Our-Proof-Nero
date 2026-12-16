import Mathlib
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [IsUltrametricDist V]

theorem operator_ultra : IsUltrametricDist (V →L[ℚ_[p]] V) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro f g
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
  intro x
  rw [add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((g.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

theorem operator_proper [FiniteDimensional ℚ_[p] V] : ProperSpace (V →L[ℚ_[p]] V) :=
  FiniteDimensional.proper ℚ_[p] _
end Q473Plus.Exact

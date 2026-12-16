import Mathlib

namespace Q484.Geometry

/-- Norm hypotheses for local analytic coordinates on an arbitrary
normed extension of the p-adic field. -/
theorem local_norm (p : ℕ) [Fact p.Prime] (L : Type*)
    [NontriviallyNormedField L] [NormedAlgebra ℚ_[p] L] :
    IsUltrametricDist L ∧ (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) ∧
      ‖(p : L)‖ < 1 ∧ ∀ m : ℕ, ‖(m : L)‖ ≤ 1 := by
  have hu : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  refine ⟨hu, ?_, ?_, IsUltrametricDist.norm_natCast_le_one L⟩
  · intro a b
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (a + b) b 0
  · rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
    exact Padic.norm_p_lt_one

end Q484.Geometry

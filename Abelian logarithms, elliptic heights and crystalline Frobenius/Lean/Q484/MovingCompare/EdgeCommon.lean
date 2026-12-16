import Q484.MovingCompare.EdgeBudget

namespace Q484.MovingCompare

theorem common_bounds {s d : ℕ} (hs : 0 < s) (hd : 0 < d) (u : ℕ) :
    let C := (s : ℝ) + Real.log d / Real.log 2 + ((u : ℝ)^100)⁻¹ - ((s : ℝ)-1)/2
    let H := ((s : ℝ)-1)/2
    0 ≤ C ∧ 0 ≤ H ∧
      C + H ≤ (s : ℝ) + Real.log d / Real.log 2 + ((u : ℝ)^100)⁻¹ ∧
      1 ≤ (s : ℝ) - 2*H := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl := div_nonneg (Real.log_nonneg hd') (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hu : 0 ≤ ((u : ℝ)^100)⁻¹ := by positivity
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Q484.MovingCompare

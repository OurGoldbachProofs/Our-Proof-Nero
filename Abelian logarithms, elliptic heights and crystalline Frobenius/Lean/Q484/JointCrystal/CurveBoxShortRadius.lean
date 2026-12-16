import Q484.HeightGrid.HJet

namespace Q484.JointCrystal

theorem curveBoxShortRadius (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖ := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  exact ⟨(p : ℝ)⁻¹, inv_pos.mpr (zero_lt_one.trans_le h),
    inv_le_one_of_one_le₀ h, Q484.HeightGrid.hJet_factorial p K⟩

end Q484.JointCrystal

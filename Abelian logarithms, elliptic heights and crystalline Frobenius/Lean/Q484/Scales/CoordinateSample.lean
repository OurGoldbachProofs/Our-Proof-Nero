import Q484.Scales.Paper

namespace Q484.Scales
open Filter

theorem PaperScale.coordinate_sample {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
      ∀ (M₀ A₀ H₂ : ℝ) (n : ℕ), M₀ ≤ R^C → A₀ ≤ R^C → H₂ ≤ R^C →
        n ≤ auxU k (m i) →
        Real.exp ((m i : ℝ) * (2*M₀ + A₀ + H₂)) ^ n ≤
          (2 : ℝ)^((m i : ℝ)*R^(C+1)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [(h.U_R k 1 zero_lt_one).def
    (show 0 < Real.log 2 / 4 by positivity)] with i hu
  intro R M₀ A₀ H₂ n hM hA hH hn
  have hr : 0 < R := smoothR_pos _
  change ‖(auxU k (m i) : ℝ)^(1 : ℝ)‖ ≤ Real.log 2 / 4 * ‖R^(1 : ℝ)‖ at hu
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hr.le,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i)))] at hu
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn |>.trans hu
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.exp_le_exp, Real.rpow_add hr, Real.rpow_one]
  calc
    _ ≤ (n : ℝ) * ((m i : ℝ) * (4 * R^C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [hM,hA,hH]) (by positivity)) (by positivity)
    _ ≤ Real.log 2 / 4 * R * ((m i : ℝ) * (4 * R^C)) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = _ := by ring

end Q484.Scales

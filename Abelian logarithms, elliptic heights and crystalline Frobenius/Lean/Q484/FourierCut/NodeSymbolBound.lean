import Q484.FourierCut.NodeDirectionBound

namespace Q484.FourierCut

theorem node_symbol_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) {B : ℝ}
    (h : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ B) :
    ∀ i j, ‖M i j‖ ≤ B := by
  intro i j
  have hp : 0 < 2 * Real.pi := by positivity
  have he : ‖symbolDirections M i j‖ * (2 * Real.pi) = ‖M i j‖ := by
    rw [symbolDirections, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two,
      div_mul_cancel₀ _ hp.ne']
  rw [← he]
  exact (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k => ‖symbolDirections M i k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) hp.le).trans (h i)

end Q484.FourierCut

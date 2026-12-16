import Q484.Tensor.Sides
import Q484.Tensor.Cost

namespace Q484.Tensor

-- From the integer lattice budget to the repeated-register gain, 569–576,
-- 723–735. Natural logarithms give a slightly weaker constant per side.
theorem rectangular_repeat {w b : ℕ} (x : Fin w → Fin b → ℤ)
    (n : ℕ) {D t η d : ℝ} (hw : 0 < w) (hx : ∀ i, x i ≠ 0)
    (hD : 1 ≤ D) (ht : 0 ≤ t) (hη : 0 ≤ η) (hd : 0 < d)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, ‖x i‖) ≤ d) :
    let Q := ((∏ i, sideMultiplier (fun j => ‖x j‖) D t η i : ℕ) : ℝ)
    (n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈d / Q⌉₊ : ℝ)^n) := by
  intro Q
  have hpos : 0 < Q := by
    unfold Q
    exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ =>
      side_multiplier_pos (fun j => integral_side_norm_ge_one (x j) (hx j)) hD ht hη i)
  apply cost_log_repeat hd hpos w n
  apply (div_le_iff₀ hd).2
  refine (integral_side_product_le x hw hx hD ht hη budget).trans ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hD),
    show Real.log D * (-η / 2) = -(η / 2 * Real.log D) by ring]
  exact le_of_eq (by ring)

end Q484.Tensor

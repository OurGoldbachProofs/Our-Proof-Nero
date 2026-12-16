import Mathlib

namespace Q484.Height
open Filter

private theorem scale_affine (a c D t : ℝ) (ht : 1 ≤ t)
    (hd : |a| + |c| ≤ D) : a*t + c ≤ D*t := by
  calc
    _ ≤ |a| * t + |c| * t := add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith))
      ((le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) ht))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hd (by linarith)

theorem marked_scale_bounds (n e : ℂ) (A₀ V Z H : ℝ) (b r N : ℕ) :
    ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, ∃ C : ℝ,
      1 ≤ C ∧ ‖e‖ ≤ C ∧ ‖1/n‖ ≤ C ∧
      (‖n‖*(2*A₀*(k:ℝ)^b) + V)/(‖n‖*H) ≤ C ∧
      (‖n‖*(k:ℝ)^b + Z + ‖e‖*(2*V*((‖n‖*(2*A₀*(k:ℝ)^b) + V)/(‖n‖*H))))/H ≤ C ∧
      (N:ℝ)^(2*r) * (5*C^2)^(2*r) ≤ (k:ℝ)^d := by
  let a := ‖n‖*(2*A₀)/(‖n‖*H)
  let c := V/(‖n‖*H)
  let f := (‖n‖ + ‖e‖*(2*V*a))/H
  let g := (Z + ‖e‖*(2*V*c))/H
  let D := 1 + ‖e‖ + ‖1/n‖ + (|a| + |c|) + (|f| + |g|)
  have hD : 1 ≤ D := by unfold D; linarith [norm_nonneg e, norm_nonneg (1/n), abs_nonneg a, abs_nonneg c, abs_nonneg f, abs_nonneg g]
  refine ⟨1 + b*2*(2*r), ?_⟩
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((N:ℝ)^(2*r) * (5*D^2)^(2*r)))] with k hk hcoeff
  have hk' : 1 ≤ (k:ℝ)^b := one_le_pow₀ hk
  have hDC := le_mul_of_one_le_right (zero_le_one.trans hD) hk'
  refine ⟨D*(k:ℝ)^b, hD.trans hDC, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by unfold D; linarith [norm_nonneg (1/n), abs_nonneg a, abs_nonneg c, abs_nonneg f, abs_nonneg g]) hDC
  · exact le_trans (by unfold D; linarith [norm_nonneg e, abs_nonneg a, abs_nonneg c, abs_nonneg f, abs_nonneg g]) hDC
  · apply le_trans _ (scale_affine a c D _ hk' (by
      unfold D
      linarith [norm_nonneg e, norm_nonneg (1/n), abs_nonneg f, abs_nonneg g]))
    exact le_of_eq (by unfold a c; ring)
  · apply le_trans _ (scale_affine f g D _ hk' (by
      unfold D
      linarith [norm_nonneg e, norm_nonneg (1/n), abs_nonneg a, abs_nonneg c]))
    exact le_of_eq (by unfold f g a c; ring)
  · calc
      _ = ((N:ℝ)^(2*r) * (5*D^2)^(2*r)) * (k:ℝ)^(b*2*(2*r)) := by
        rw [pow_mul (k:ℝ) (b*2), pow_mul (k:ℝ) b, mul_pow D, ← mul_assoc (5:ℝ),
          mul_pow (5*D^2), mul_assoc]
      _ ≤ _ := by
        rw [pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

end Q484.Height


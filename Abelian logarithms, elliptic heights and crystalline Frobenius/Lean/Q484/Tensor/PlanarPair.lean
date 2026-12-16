import Q484.Tensor.PlanarWidth
import Q484.Spectral.HalfPerimeter

namespace Q484.Tensor
open Real Q484.Spectral MeasureTheory

private theorem planarShift (a : ℝ) :
    (∫ x in (0 : ℝ)..π, |sin (x + a)|) = 2 := by
  let f := fun x : ℝ => |sin x|
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    continuous_sin.abs.intervalIntegrable _ _
  have h0 : (∫ x in (0 : ℝ)..π, f x) = 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..π, sin x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le pi_pos.le] at hx
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      _ = 2 := by rw [integral_sin]; norm_num
  have hp : (∫ x in (0 : ℝ)..a, f x) = ∫ x in π..(a + π), f x := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := a) f π
    have hper : (fun x => f (x + π)) = f := by
      funext x
      simp [f, sin_add_pi]
    rw [hper, zero_add] at h
    exact h
  change (∫ x in (0 : ℝ)..π, f (x + a)) = 2
  rw [intervalIntegral.integral_comp_add_right f a, zero_add, add_comm π a]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (a+π))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (a+π))
  linarith

theorem planarPair (p q : ℝ × ℝ) :
    (∫ θ in (0 : ℝ)..π, |proj θ p - proj θ q|) = 2 * cartesianLength p q := by
  let z : ℂ := ⟨p.2 - q.2, p.1 - q.1⟩
  have hn : ‖z‖ = cartesianLength p q := by
    rw [Complex.norm_def, Complex.normSq_apply, cartesianLength]
    dsimp [z]
    ring_nf
  have he (θ : ℝ) : |proj θ p - proj θ q| = ‖z‖ * |sin (θ + z.arg)| := by
    rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul]
    congr 1
    rw [sin_add, mul_add, mul_left_comm ‖z‖, Complex.norm_mul_cos_arg,
      mul_left_comm ‖z‖, Complex.norm_mul_sin_arg]
    simp only [proj, z]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, planarShift, hn, mul_comm]

end Q484.Tensor

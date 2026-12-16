import Q484.Scales.PaperDefs

namespace Q484.ThetaPlace
open Q484.Scales Asymptotics Filter

theorem rescaleLimits {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ))) :
    Tendsto (fun i => (D i)^((1+θ)/2)) atTop atTop ∧
    (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log ((D i)^((1+θ)/2))) ∧
    (fun i => Real.log ((D i)^((1+θ)/2))) =o[atTop] (fun i => Real.log (M i : ℝ)) := by
  have hp : 0 < (1+θ)/2 := by positivity
  refine ⟨(tendsto_rpow_atTop hp).comp hd, ?_, ?_⟩
  · apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [hr.bound (mul_pos hε hp), hd.eventually (eventually_gt_atTop 0)] with i h hi
    simp only [Real.log_rpow hi, norm_mul, Real.norm_of_nonneg hp.le, ← mul_assoc]
    exact h
  · apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [hl.bound hε, hd.eventually (eventually_gt_atTop 0)] with i h hi
    simp only [Real.log_rpow hi, norm_mul, Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht1] : (1+θ)/2 ≤ 1)).trans h

end Q484.ThetaPlace

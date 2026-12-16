import Q484.Tensor.Precision
import Q484.Scales.PaperDefs

namespace Q484.CompareFull
open Q484.Tensor Q484.Scales Filter Asymptotics

/-- §2.1. For each fixed strengthened test the two distances hold on
the same tail of the selected sequence. -/
theorem testDistance {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {a : ℝ} (_ha : 0 < a) (t : ℝ) :
    ∀ᶠ i in atTop,
      (2 : ℝ)^(-((M i : ℝ)^4)) ≤ (2 : ℝ)^(-2*((M i : ℝ)*(D i)^(2*a))) ∧
      (2 : ℝ)^(-((M i : ℝ)^4)) ≤
        (2 : ℝ)^(-((M i : ℝ)*(D i)^(2*a)*smoothR (M i)^t)) := by
  have hp : ∀ᶠ i in atTop, 0 < D i ∧ 0 < smoothR (M i) :=
    (hd.eventually (eventually_gt_atTop 0)).mono fun i hi => ⟨hi, smoothR_pos _⟩
  obtain ⟨ho, hs⟩ := precision_four_tests (fun i => (M i : ℝ)) D
    (fun i => smoothR (M i)) (fun i => (2 : ℝ)^(-((M i : ℝ)^4))) a
    (tendsto_natCast_atTop_atTop.comp hm) hp hr hl (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [ho, hs t] with i h₁ h₂
  exact ⟨by rw [neg_mul]; exact h₁, h₂⟩

end Q484.CompareFull

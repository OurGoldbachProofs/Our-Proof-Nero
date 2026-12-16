import Q484.Smooth.Convolve

open MeasureTheory

namespace Q484.Smooth

/- The bit test on the unit circle in line 525. -/
theorem halfIndicator_periodic (b : Bool) : Function.Periodic (halfIndicator b) 1 := by
  intro t
  have h : Int.fract (t + 1) = Int.fract t := by
    simpa using Int.fract_add_intCast t (1 : ℤ)
  unfold halfIndicator
  rw [h]

theorem halfConvolution_comm {K : ℝ → ℝ} (hK : Function.Periodic K 1)
    (b : Bool) (x : ℝ) :
    (∫ t in Set.Ioc (-(1/2 : ℝ)) (1/2), K (x - t) * halfIndicator b t) =
      halfConvolution (volume.restrict (Set.Ioc (-(1/2 : ℝ)) (1/2))) K b x := by
  let f := fun t : ℝ => K t * halfIndicator b (x - t)
  have hp : Function.Periodic f 1 := by
    intro t
    have hi := halfIndicator_periodic b (x - (t + 1))
    rw [show x - (t + 1) + 1 = x - t by ring] at hi
    dsimp only [f]
    rw [hK t, ← hi]
  have he := hp.intervalIntegral_add_eq (x - 1/2) (-(1/2))
  rw [show x - 1/2 + 1 = x - -(1/2) by ring,
      show -(1/2 : ℝ) + 1 = 1/2 by norm_num] at he
  have hs := (intervalIntegral.integral_comp_sub_left
    (a := -(1/2)) (b := 1/2) f x).trans he
  rw [intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
      intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)] at hs
  simpa only [f, sub_sub_cancel, halfConvolution] using hs

theorem halfConvolution_comm_Icc {K : ℝ → ℝ} (hK : Function.Periodic K 1)
    (b : Bool) (x : ℝ) :
    (∫ t in Set.Icc (-(1/2 : ℝ)) (1/2), K (x - t) * halfIndicator b t) =
      halfConvolution (volume.restrict (Set.Icc (-(1/2 : ℝ)) (1/2))) K b x := by
  unfold halfConvolution
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  exact halfConvolution_comm hK b x

end Q484.Smooth

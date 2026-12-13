import LebFarError
open Real Filter MeasureTheory
open scoped Real
noncomputable section
namespace Leb
namespace Far
def clipped (n : ℕ) (C : ℝ) (t : ℝ) :=
  max 0 (r n * w t - C / (n : ℝ)^8)

theorem clip_cont (n : ℕ) (C : ℝ) : Continuous (clipped n C) := by
  unfold clipped w
  fun_prop

theorem clip_bounds {n : ℕ} (hn : 1 ≤ (n : ℝ)) {C : ℝ} (hc : 0 ≤ C) (t : ℝ) :
    0 ≤ clipped n C t ∧ clipped n C t ≤ w t ∧
    w t - clipped n C t ≤ (1+C) * discrepancy n t := by
  have hh : 0 ≤ h n := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn)) (by positivity)
  have hr : r n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have hw : 0 ≤ w t := abs_nonneg _
  have upper : w t ≤ 1 := abs_sin_le_one _
  have ee : 1 - r n ≤ h n := by
    unfold r
    linarith [Real.add_one_le_exp (-h n)]
  have lower : w t - r n * w t ≤ h n := by
    nlinarith [mul_le_mul_of_nonneg_right ee hw, mul_le_mul_of_nonneg_left upper hh]
  have he : 0 ≤ C / (n : ℝ)^8 := by positivity
  refine ⟨le_max_left _ _,max_le hw (by nlinarith [mul_le_of_le_one_left hw hr]),?_⟩
  have ed : h n + 1/(n:ℝ)^8 ≤ discrepancy n t := by
    unfold discrepancy
    linarith [abs_nonneg (smoothA (zeros n) t - 2 / π * w t),
      abs_nonneg (smoothB (zeros n) t - 1 / π * w t)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ed (show 0 ≤ 1+C by positivity))
  have low : r n * w t - C / (n:ℝ)^8 ≤ clipped n C t := le_max_right _ _
  rw [div_eq_mul_inv] at low
  rw [one_div]
  nlinarith [mul_nonneg hc hh,show 0 ≤ ((n:ℝ)^8)⁻¹ by positivity]

theorem cross_amgm {a b c d u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : Real.sqrt 2 / π * u ≤ Real.sqrt (a*b))
    (h₂ : Real.sqrt 2 / π * v ≤ Real.sqrt (c*d)) :
    2/π*u*(1/π*v) + 2/π*v*(1/π*u) ≤ a*d+c*b := by
  have ht := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hm : Real.sqrt (a*b)*Real.sqrt (c*d) = Real.sqrt (a*d)*Real.sqrt (c*b) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a*b),← Real.sqrt_mul (by positivity : 0 ≤ a*d)]
    ring_nf
  rw [hm,show Real.sqrt 2 / π * u * (Real.sqrt 2 / π * v)
      = 2/π*u*(1/π*v) by
        calc
          _ = (Real.sqrt 2)^2 / π * u * (1/π*v) := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]] at ht
  nlinarith [sq_nonneg (Real.sqrt (a*d) - Real.sqrt (c*b)),
    Real.sq_sqrt (by positivity : 0 ≤ a*d),Real.sq_sqrt (by positivity : 0 ≤ c*b)]
end Far
end Leb

import LebNearGrid
import LebNearBase
import LebNearWeight
import LebNearOsc

open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

private theorem signed_bound (x : Fin n → ℝ) (t : ℝ)
    (hJ : (J x t).re ≤ 0)
    (fourier : (∑ j, (w (phi x j + t/2) - a t) * quotient x j t) =
       2*(2/π - a t)*sin (n*t) -
       4/π * (sin (n*t) * (J x t).re + cos (n*t) * (J x t).im)) :
    2*(2/π-a t)*|sin (n*t)| ≤ reflected x t +
      4/π*(Real.sign (sin (n*t))*cos (n*t)*(J x t).im) := by
  have h := Finset.abs_sum_le_sum_abs
    (fun j => (w (phi x j + t/2) - a t) * quotient x j t) Finset.univ
  rw [fourier] at h
  simp only [abs_mul] at h
  rw [reflected]
  rcases lt_trichotomy (sin (n*t)) 0 with neg|eq|pos
  · rw [Real.sign_of_neg neg, abs_of_neg neg]
    have q := mul_nonneg (show 0 ≤ 4/π by positivity) (mul_nonneg_of_nonpos_of_nonpos neg.le hJ)
    linarith only [(abs_le.mp h).1, q]
  · rw [eq,Real.sign_zero]
    simp only [abs_zero, mul_zero,zero_mul, add_zero]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [Real.sign_of_pos pos, abs_of_pos pos]
    have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4/π by positivity) (mul_nonpos_of_nonneg_of_nonpos pos.le hJ)
    linarith only [(abs_le.mp h).2, q]

theorem near_integral_bound (x : Fin n → ℝ) (hn : 2 ≤ n) {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (zero : (J x 0).im = 0)
    (lip : ∀ s t, |(J x s).im - (J x t).im| ≤ L * |s-t|)
    (neg : ∀ t, (J x t).re ≤ 0)
    (fourier : ∀ t, (∑ j, (w (phi x j + t/2) - a t) * quotient x j t) =
       2*(2/π - a t)*sin (n*t) -
       4/π * (sin (n*t) * (J x t).re + cos (n*t) * (J x t).im))
    (iz : IntervalIntegrable (fun t => g d (a t) / a t * reflected (zeros n) t) volume (-π) π)
    (ix : IntervalIntegrable (fun t => g d (a t) / a t * reflected x t) volume (-π) π) :
    near d (zeros n) ≤ near d x +
      1/π*(∫ t in (-π)..π, g d (a t) / a t * (Real.sign (sin (n*t)) * cos (n*t) * (J x t).im)) +
      1/4*(∫ t in (-π)..π, g d (a t) / a t * ((2*π/n+4*(a t)^2) * |sin (n*t)|)) := by
  have o := oscillatory_integrable (f := fun t => (J x t).im) hd hL zero lip n
  have q := o.const_mul (4/π)
  have e := weight_error_integrable n d hd (by omega)
  have h := intervalIntegral.integral_mono_on (show -π ≤ π by linarith [Real.pi_pos]) iz ((ix.add q).add e)
    (by
      intro t _
      have h1 := signed_bound x t (neg t) (fourier t)
      have hh : reflected (zeros n) t ≤ reflected x t +
          4/π*(Real.sign (sin (n*t))*cos (n*t)*(J x t).im) +
          (2*π/n+4*(a t)^2)*|sin (n*t)| := by
        linarith only [grid_upper hn t,h1]
      have h0 : 0 ≤ g d (a t) / a t := by unfold g a w; positivity
      apply (mul_le_mul_of_nonneg_left hh h0).trans
      exact le_of_eq (by ring))
  rw [intervalIntegral.integral_add (ix.add q) e,intervalIntegral.integral_add ix q,
    intervalIntegral.integral_const_mul] at h
  unfold near
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1/4 by norm_num)).trans
  exact le_of_eq (by ring)
#print axioms near_integral_bound
end Leb

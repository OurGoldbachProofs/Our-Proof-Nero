import Q484.JointCrystal.CurveBoxTaylorBound
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
set_option maxHeartbeats 1600000

variable {K : Type*} [NormedField K]

theorem curveBoxTaylorSeries_derivative (P : PowerSeries K) (z : K) :
    derivative (curveBoxTaylorSeries P z) = curveBoxTaylorSeries (derivative P) z := by
  ext i
  rw [coeff_derivative,curveBoxTaylorSeries_coeff,curveBoxTaylorSeries_coeff,← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [coeff_derivative,← Nat.add_assoc]
  have h := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq (k+i) i)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
  linear_combination -coeff (k+i+1) P * z^k * h

theorem curveBoxTaylorSeries_zero (P : PowerSeries K) (z : K) :
    constantCoeff (curveBoxTaylorSeries P z) = hValue P z := by
  rw [← coeff_zero_eq_constantCoeff,curveBoxTaylorSeries_coeff]
  simp only [hValue,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]

end Q484.JointCrystal


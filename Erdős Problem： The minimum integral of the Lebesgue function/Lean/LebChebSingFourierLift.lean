import Mathlib
open Real AddCircle
namespace Leb
noncomputable section
local instance : Fact (0 < π) := ⟨Real.pi_pos⟩
private theorem periodic_absSin : Function.Periodic (fun x : ℝ => (↑|Real.sin x| : ℂ)) π :=
  fun x => by simp [Real.sin_add_pi]

def absSin : C(AddCircle π, ℂ) where
  toFun := periodic_absSin.lift
  continuous_toFun := by
    apply continuous_quot_lift
    fun_prop

theorem absSin_apply (x : ℝ) : absSin (x : AddCircle π) = (↑|Real.sin x| : ℂ) :=
  periodic_absSin.lift_coe x

theorem absSin_coeff (k : ℤ) : fourierCoeff absSin k =
    fourierCoeffOn Real.pi_pos (fun x : ℝ => (Real.sin x : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral, sub_zero, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hx
  rw [absSin_apply, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)]

theorem phase_apply (k : ℤ) (x : ℝ) :
    (fourier k (x : AddCircle π)).re = Real.cos (2 * (k:ℝ) * x) := by
  rw [fourier_coe_apply]
  have h : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show 2 * (π:ℂ) * Complex.I * k * x / π = ↑(2 * (k:ℝ) * x) * Complex.I by
        push_cast
        field_simp]
  simp [Complex.exp_re]
#print axioms absSin_coeff
#print axioms phase_apply
end
end Leb

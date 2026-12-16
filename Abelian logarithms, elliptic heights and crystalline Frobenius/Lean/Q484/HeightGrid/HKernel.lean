import Q484.HeightGrid.HValue

namespace Q484.HeightGrid
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def hTail (P : PowerSeries K) : PowerSeries K := PowerSeries.mk fun n => P.coeff (n+1)

theorem hTail_spec {P : PowerSeries K} (h : constantCoeff P = 0) : X * hTail P = P := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,h]
  | succ n => rw [coeff_succ_X_mul, hTail, coeff_mk]

def hPrimitive (P : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if n = 0 then 0 else P.coeff (n-1) / (n : K)

theorem hPrimitive_zero (P : PowerSeries K) : constantCoeff (hPrimitive P) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, hPrimitive, coeff_mk, if_pos rfl]

theorem hPrimitive_deriv (P : PowerSeries K) : derivative (hPrimitive P) = P := by
  ext n
  rw [coeff_derivative, hPrimitive, coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel,
    Nat.cast_add_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

def hLogKernel (U A : PowerSeries K) (b : K) : PowerSeries K :=
  hPrimitive (hTail (derivative (X*U) + A) * U⁻¹ - C b)

theorem hLogKernel_zero (U A : PowerSeries K) (b : K) :
    constantCoeff (hLogKernel U A b) = 0 := hPrimitive_zero _

theorem hLogKernel_deriv {U A : PowerSeries K} (b : K)
    (hu : constantCoeff U = 1) (ha : constantCoeff A = -1) :
    (X*U) * derivative (hLogKernel U A b) =
      derivative (X*U) - (X*U) * C b + A := by
  have hc : constantCoeff (derivative (X*U) + A) = 0 := by
    rw [map_add, ha, ← coeff_zero_eq_constantCoeff, coeff_derivative, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff, hu]
    simp
  have hi := PowerSeries.mul_inv_cancel U (show constantCoeff U ≠ 0 by rw [hu]; exact one_ne_zero)
  rw [hLogKernel, hPrimitive_deriv, mul_sub, mul_mul_mul_comm, hi, mul_one, hTail_spec hc]
  ring

end
end Q484.HeightGrid

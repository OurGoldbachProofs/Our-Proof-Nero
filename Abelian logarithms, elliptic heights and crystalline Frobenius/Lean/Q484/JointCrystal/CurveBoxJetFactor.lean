import Q484.JointCrystal.CurveBoxGermResidual
import Q484.JointCrystal.CurveBoxShiftEvaluate

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid
set_option maxHeartbeats 1200000

variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]
    (D : CurveBoxShort K V)

private theorem jetFirst (F : PowerSeries K) :
    constantCoeff (derivative F) = coeff 1 F := by
  rw [← coeff_zero_eq_constantCoeff,coeff_derivative]
  simp

theorem jetData (x y : K) :
    constantCoeff (derivative (D.shiftA x y)) = 0 ∧
      constantCoeff (derivative (D.X₀ * D.Y₀⁻¹)) = 0 := by
  obtain ⟨dx,_,dy,_⟩ := D.germDerivative
  rw [← jetFirst] at dx dy
  have da := (D.germResidual x y).2.1
  rw [← jetFirst] at da
  constructor
  · simpa [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_inv',D.hx,D.hy,dx,dy] using da
  · simp [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_inv',dx,dy]

theorem jetFactor (x y m : K) :
    constantCoeff (D.shiftFactor x y m) = 1 ∧
    constantCoeff (derivative (D.shiftFactor x y m)) = -m := by
  constructor
  · simp [shiftFactor,shiftA,hUnit]
  · simp [shiftFactor,hParameter,Derivation.leibniz,smul_eq_mul,D.hx,D.hy,(D.jetData x y).1]

theorem jetShiftH (x y b : K) :
    constantCoeff (D.shiftH x y b) = 1 ∧
    constantCoeff (derivative (D.shiftH x y b)) = -b := by
  obtain ⟨da,du⟩ := D.jetData x y
  rw [jetFirst] at da du
  have ht : constantCoeff (hTail (derivative (X*(D.X₀*D.Y₀⁻¹)) + D.shiftA x y)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,hTail,coeff_mk,map_add,coeff_derivative,
      coeff_succ_X_mul,du,da,zero_mul,zero_add]
  refine ⟨hSection_zero _ _ _,?_⟩
  rw [shiftH,hSection,hExpSeries_derivative (hLogKernel_zero _ _ _),map_mul,
    hExpSeries_constant (hLogKernel_zero _ _ _),one_mul,hLogKernel,hPrimitive_deriv,
    map_sub,map_mul,ht,zero_mul,zero_sub,constantCoeff_C]

theorem jetFactorCoeff (x y m : K) :
    constantCoeff (D.shiftFactor x y m) = 1 ∧ coeff 1 (D.shiftFactor x y m) = -m := by
  rw [← jetFirst]
  exact D.jetFactor x y m

theorem jetShiftHCoeff (x y b : K) :
    constantCoeff (D.shiftH x y b) = 1 ∧ coeff 1 (D.shiftH x y b) = -b := by
  rw [← jetFirst]
  exact D.jetShiftH x y b

end Q484.JointCrystal.CurveBoxShort

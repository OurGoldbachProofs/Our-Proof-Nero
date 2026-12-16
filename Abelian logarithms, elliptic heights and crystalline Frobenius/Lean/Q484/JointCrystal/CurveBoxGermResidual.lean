import Q484.JointCrystal.CurveBoxGermDerivative
import Q484.JointCrystal.CurveBoxShiftProduct

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid
set_option maxHeartbeats 1200000

variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]

private theorem residual_one (F H : PowerSeries K) :
    coeff 1 (F * H) = constantCoeff F * coeff 1 H + coeff 1 F * constantCoeff H := by
  have e : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [coeff_mul, e]
  simp [coeff_zero_eq_constantCoeff]

private theorem residual_two (F H : PowerSeries K) :
    coeff 2 (F * H) = constantCoeff F * coeff 2 H + coeff 1 F * coeff 1 H +
      coeff 2 F * constantCoeff H := by
  have e : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul, e]
  simp [coeff_zero_eq_constantCoeff,add_assoc]

theorem germResidual (D : CurveBoxShort K V) (x y : K) :
    coeff 0 (D.shiftA x y * D.Y₀ * D.X₀⁻¹) = -1 ∧
    coeff 1 (D.shiftA x y * D.Y₀ * D.X₀⁻¹) = 0 ∧
    coeff 2 (D.shiftA x y * D.Y₀ * D.X₀⁻¹) = -x := by
  let F := D.shiftA x y * D.Y₀ * D.X₀⁻¹
  have e : F * D.X₀ - (F * C x) * X^2 =
      -D.Y₀ + (C y * C (-(2 : K)⁻¹)) * X^3 := by
    have hx := PowerSeries.inv_mul_cancel D.X₀ (by rw [D.hx]; exact one_ne_zero)
    have hy := PowerSeries.inv_mul_cancel D.Y₀ (by rw [D.hy]; exact one_ne_zero)
    have h := curveBoxHUnit_identity x y D.X₀ D.Y₀
    unfold hQInv hRInv at h
    unfold F shiftA hQInv hRInv
    linear_combination D.Y₀ * h +
      hUnit (C y * (C (-(2 : K)⁻¹) * (X^3 * D.Y₀⁻¹))) (C x * (X^2 * D.X₀⁻¹)) * D.Y₀ * hx +
      C y * C (-(2 : K)⁻¹) * X^3 * hy
  have h₀ : constantCoeff F = -1 := by simp [F,shiftA,hUnit,D.hx,D.hy]
  obtain ⟨a,b,c,d⟩ := D.germDerivative
  have h₁ := congrArg (coeff 1) e
  have h₂ := congrArg (coeff 2) e
  rw [map_sub, residual_one, coeff_mul_X_pow', map_add, map_neg, coeff_mul_X_pow'] at h₁
  rw [map_sub, residual_two, coeff_mul_X_pow', map_add, map_neg, coeff_mul_X_pow'] at h₂
  simp [a,b,c,d,D.hx,h₀,coeff_zero_eq_constantCoeff] at h₁ h₂
  exact ⟨by rw [coeff_zero_eq_constantCoeff]; exact h₀,h₁,by
    change coeff 2 F = -x
    linear_combination h₂⟩

end Q484.JointCrystal.CurveBoxShort



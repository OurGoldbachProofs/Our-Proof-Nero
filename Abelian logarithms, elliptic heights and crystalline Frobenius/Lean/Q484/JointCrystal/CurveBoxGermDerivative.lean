import Q484.JointCrystal.CurveBoxShort

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries
set_option maxHeartbeats 2500000

theorem germDerivative {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]
    (D : CurveBoxShort K V) :
    coeff 1 D.X₀ = 0 ∧ coeff 2 D.X₀ = 0 ∧ coeff 1 D.Y₀ = 0 ∧ coeff 2 D.Y₀ = 0 := by
  have four (u : PowerSeries K) : 4*u = u+u+u+u := by ring
  have curve := D.curve
  rw [four,four] at curve
  have c₁ := congrArg (fun a : PowerSeries K => constantCoeff (derivative a)) curve
  have o₁ := congrArg (fun a : PowerSeries K => constantCoeff (derivative a)) D.ode
  simp [pow_succ,Derivation.leibniz,smul_eq_mul,two_mul,D.hx,D.hy] at c₁ o₁
  have dx : constantCoeff (derivative D.X₀) = 0 := by
    linear_combination o₁ / 2 - c₁ / 8
  have dy : constantCoeff (derivative D.Y₀) = 0 := by
    linear_combination 3 * o₁ / 4 - c₁ / 16
  have c₂ := congrArg (fun a : PowerSeries K => constantCoeff (derivative (derivative a))) curve
  have o₂ := congrArg (fun a : PowerSeries K => constantCoeff (derivative (derivative a))) D.ode
  simp [pow_succ,Derivation.leibniz,smul_eq_mul,two_mul,D.hx,D.hy,dx,dy] at c₂ o₂
  have ddy : constantCoeff (derivative (derivative D.Y₀)) = 0 := by
    linear_combination o₂ / 2
  have ddx : constantCoeff (derivative (derivative D.X₀)) = 0 := by
    linear_combination 2 * ddy / 3 - c₂ / 12
  rw [← coeff_zero_eq_constantCoeff,coeff_derivative] at dx dy
  rw [← coeff_zero_eq_constantCoeff,coeff_derivative,coeff_derivative] at ddx ddy
  norm_num at dx dy ddx ddy
  exact ⟨dx,ddx,dy,ddy⟩

end Q484.JointCrystal.CurveBoxShort


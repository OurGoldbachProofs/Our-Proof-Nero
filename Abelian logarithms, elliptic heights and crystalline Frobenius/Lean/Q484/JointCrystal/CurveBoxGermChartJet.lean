import Q484.JointCrystal.CurveBoxGermResidual
import Q484.JointCrystal.CurveBoxGermTangent

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.Signed
variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]

theorem germChartJet (D : CurveBoxShort K V) (x y a : K) (B v : PowerSeries K)
    (hx : D.X₀ = 1 + X^2*v) (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2) :
    ∃ J : PowerSeries K, X*J = -1-X*(derivative B*B⁻¹)-D.shiftA x y * D.Y₀ * D.X₀⁻¹ ∧
      constantCoeff J = 0 ∧ constantCoeff (derivative J) = x+a ∧
      ∀ u : K, constantCoeff (derivative (X*C u+J)) = u+(x+a) := by
  have hv := D.germDerivative.2.1
  rw [hx,map_add] at hv
  have shift : coeff 2 (X^2*v) = constantCoeff v := by
    change coeff (0+2) (X^2*v) = constantCoeff v
    rw [coeff_X_pow_mul,coeff_zero_eq_constantCoeff]
  have hv0 : constantCoeff v = 0 := by simpa [shift] using hv
  obtain ⟨h₀,h₁,h₂⟩ := D.germResidual x y
  rw [coeff_zero_eq_constantCoeff] at h₀
  obtain ⟨J,hJ,cJ,dJ⟩ := curveBoxGermTangent B v _ a x hv0 hb hdb hc h₀ h₁ h₂
  refine ⟨J,hJ,cJ,dJ,?_⟩
  intro u
  simp [Derivation.leibniz,smul_eq_mul,dJ]

end Q484.JointCrystal.CurveBoxShort


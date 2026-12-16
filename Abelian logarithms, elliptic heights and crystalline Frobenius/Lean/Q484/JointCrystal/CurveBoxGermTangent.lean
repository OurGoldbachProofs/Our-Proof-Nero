import Q484.JointCrystal.CurveBoxSigmaLog

namespace Q484.JointCrystal
open PowerSeries Q484.Signed

/-- In the chart translated by T, the regular part of −ζ−m(T,·) has derivative x(T)+a. -/
theorem curveBoxGermTangent {K : Type} [Field K] [CharZero K]
    (B v M : PowerSeries K) (a x : K) (hv : constantCoeff v = 0)
    (hb : constantCoeff B = 1) (hdb : constantCoeff (derivative B) = 0)
    (hc : sigmaCurv B = -(v+C a)*B^2)
    (h₀ : constantCoeff M = -1) (h₁ : coeff 1 M = 0) (h₂ : coeff 2 M = -x) :
    ∃ J : PowerSeries K, X*J = -1-X*(derivative B*B⁻¹)-M ∧
      constantCoeff J = 0 ∧ constantCoeff (derivative J) = x+a := by
  have log := curveBoxSigmaDLog (by rw [hb]; exact one_ne_zero : constantCoeff B ≠ 0) hc
  have dl := congrArg (coeff 0) log
  rw [coeff_derivative] at dl
  have jet : coeff 1 (derivative B*B⁻¹) = -a := by
    simpa [coeff_zero_eq_constantCoeff,hv] using dl
  obtain ⟨J,hJ⟩ := X_dvd_iff.mpr
    (show constantCoeff (-1-X*(derivative B*B⁻¹)-M) = 0 by simp [h₀])
  refine ⟨J,hJ.symm,?_,?_⟩
  · have e := congrArg (coeff 1) hJ
    simp only [map_sub,map_neg,h₁] at e
    simpa [coeff_zero_eq_constantCoeff,hdb] using e.symm
  · have e := congrArg (coeff 2) hJ
    simp only [map_sub,map_neg,h₂] at e
    rw [← coeff_zero_eq_constantCoeff,coeff_derivative]
    simpa [sub_eq_add_neg,add_comm,jet] using e.symm

end Q484.JointCrystal


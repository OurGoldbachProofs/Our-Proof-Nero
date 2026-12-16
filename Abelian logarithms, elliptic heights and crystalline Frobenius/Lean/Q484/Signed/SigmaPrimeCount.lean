import Q484.Signed.SigmaPointPrime
import Q484.Signed.SigmaFiniteOrder
import Q484.Signed.SigmaIdealCount

namespace Q484.Signed
open scoped nonZeroDivisors
open IsDedekindDomain WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    [IsDedekindDomain W.CoordinateRing]

noncomputable def sigmaPrimeAt (P : W.Point) (h : P ≠ 0) :
    HeightOneSpectrum W.CoordinateRing :=
  ⟨sigmaPointIdeal P, sigma_point_ideal_prime h, sigma_point_ideal_ne P⟩

theorem sigmaPrimeAt_count (P T : W.Point) (h : P ≠ 0) (ht : T ≠ 0) :
    FractionalIdeal.count W.FunctionField (sigmaPrimeAt P h)
      (sigmaPointIdeal T : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      sigmaIdealCount (sigmaPointIdeal P) (sigmaPointIdeal T) := by
  classical
  rw [sigmaIdealCount_prime _ _ (sigma_point_ideal_ne T) (sigma_point_ideal_prime ht)]
  by_cases he : P = T
  · subst T
    rw [if_pos rfl]
    exact FractionalIdeal.count_self W.FunctionField (sigmaPrimeAt P h)
  · rw [if_neg (sigma_point_ideal_injective.ne he)]
    exact FractionalIdeal.count_maximal_coprime W.FunctionField (sigmaPrimeAt P h)
      (w := sigmaPrimeAt T ht) (fun eq => he (sigma_point_ideal_injective
        (congrArg HeightOneSpectrum.asIdeal eq.symm)))

theorem sigmaPrimeAt_x (P T : W.Point) (h : P ≠ 0) (ht : T ≠ 0) :
    FractionalIdeal.count W.FunctionField (sigmaPrimeAt P h)
      (sigmaXIdeal T : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      sigmaIdealCount (sigmaPointIdeal P) (sigmaXIdeal T) := by
  rw [sigma_x_ideal_factor, FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr (sigma_point_ideal_ne _))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (sigma_point_ideal_ne _)),
    sigmaPrimeAt_count P (-T) h (neg_ne_zero.mpr ht), sigmaPrimeAt_count P T h ht,
    sigmaIdealCount_mul _ _ _ (sigma_point_ideal_ne _) (sigma_point_ideal_ne _)]

end Q484.Signed

import Q484.Height.BernardiBaseChange
import Q484.Height.BernardiShift
import Q484.Height.BernardiCorrection
import Q484.Height.BernardiExpLaw
import Q484.Height.BernardiOddValue

namespace Q484.Height
open PowerSeries Q484.Signed

/-- The complex reciprocal identity concerns the classical sigma, before
the quadratic exponential correction. No evaluation is transported across
the field embedding. -/
theorem bernardi_transport {F : Type*} [Field F] {K : Type*} [NormedField K] [CharZero K]
    {P : PowerSeries K} (even : sigmaEven P) (c : K) (ι : K →+* F)
    (fw : ∀ a b : F, ReciprocalFactor (PowerSeries.map ι (bernardiSeries (P+C c))) a b)
    (u v : K) :
    rescale (u+v) (bernardiSeries P) * rescale (u-v) (bernardiSeries P) =
      (rescale v (bernardiSeries P))^2 * rescale u (sigmaCurv (bernardiSeries P)) -
      (rescale u (bernardiSeries P))^2 * rescale v (sigmaCurv (bernardiSeries P)) := by
  have ec : sigmaEven (P + C c) := by
    intro i hi
    have hn : i ≠ 0 := by obtain ⟨j,hj⟩ := hi; omega
    simp [even i hi, coeff_C, hn]
  obtain ⟨g,hg,_,cg⟩ := bernardi_series_factor ec
  have norm : coeff 1 (bernardiSeries (P+C c)) = 1 := by
    rw [hg,show 1 = Nat.succ 0 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,cg]
  have ode : derivative (sigmaExp c) = C (2*(c/2)) * X * sigmaExp c := by
    rw [show 2*(c/2) = c by ring, sigmaExp_derivative]
  rw [bernardi_shift even c]
  exact bernardi_correction_fw _ _ (c/2) u v ode (bernardi_exp_law c u v)
    (bernardi_odd_coeff ec) norm ((reciprocalFactor_map_iff ι _ u v).mp (fw _ _))

end Q484.Height

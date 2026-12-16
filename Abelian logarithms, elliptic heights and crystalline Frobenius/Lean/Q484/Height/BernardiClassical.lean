import Q484.Height.BernardiUnique
import Q484.Height.BernardiRationalSeries

namespace Q484.Height
open PowerSeries Q484.Signed

theorem bernardi_classical_unique {K : Type*} [Field K] [CharZero K]
    (P g : PowerSeries K) (cg : constantCoeff g = 1)
    (dg : constantCoeff (derivative g) = 0)
    (curv : X^2 * sigmaCurv (X*g) = -(1+X^2*P) * (X*g)^2) :
    X*g = bernardiSeries P := by
  let t := bernardiPrimitive (bernardiPrimitive (-P))
  let b := subst t (PowerSeries.exp K)
  have ht : constantCoeff t = 0 := by simp [t]
  have hs := HasSubst.of_constantCoeff_zero' ht
  have cb : constantCoeff b = 1 := by
    have hz : constantCoeff (subst t (PowerSeries.exp K - 1) : PowerSeries K) = 0 :=
      constantCoeff_subst_eq_zero ht _ (by simp [constantCoeff_exp])
    rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero,
      coe_substAlgHom hs] at hz
    exact hz
  have db : constantCoeff (derivative b) = 0 := by
    unfold b
    rw [derivative_subst hs, derivative_exp]
    simp [t, bernardiPrimitive_derivative]
  let w := g*b⁻¹
  have nb : constantCoeff b ≠ 0 := by rw [cb]; exact one_ne_zero
  have hw : w*b = g := by rw [show w = g*b⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel b nb, mul_one]
  have hw0 : constantCoeff w = 1 := by simp [w,cg,cb,PowerSeries.constantCoeff_inv]
  have hw1 : constantCoeff (derivative w) = 0 := by
    have h := congrArg (fun f : PowerSeries K => constantCoeff (derivative f)) hw
    simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, cb, db, dg,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] using h
  have ratio : X*g = w * bernardiSeries P := by
    change X*g = w*(X*b)
    rw [← hw]; ring
  have nz : bernardiSeries P ≠ 0 := by
    change X*b ≠ 0
    exact mul_ne_zero X_ne_zero (fun h => nb (by rw [h,map_zero]))
  exact bernardi_ratio_unique (pow_ne_zero 2 X_ne_zero) nz ratio hw0 hw1 curv
    (bernardi_series_curvature P)

theorem bernardi_classical_factor (P : PowerSeries ℚ) (g : PowerSeries ℂ)
    (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (curv : X^2 * sigmaCurv (X*g) =
      -(1+X^2*PowerSeries.map (algebraMap ℚ ℂ) P) * (X*g)^2)
    (fw : ∀ a b : ℂ, ReciprocalFactor (X*g) a b) :
    ∀ a b : ℂ, ReciprocalFactor
      (PowerSeries.map (algebraMap ℚ ℂ) (bernardiSeries P)) a b := by
  rw [bernardiSeries_map, ← bernardi_classical_unique _ g cg dg curv]
  exact fw

end Q484.Height

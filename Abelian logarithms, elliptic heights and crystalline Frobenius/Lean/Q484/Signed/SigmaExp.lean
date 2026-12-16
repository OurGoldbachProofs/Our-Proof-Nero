import Mathlib

namespace Q484.Signed
open PowerSeries

variable {L : Type*} [Field L] [CharZero L]

/-- Quadratic exponential in the formal parameter. -/
noncomputable def sigmaExp (c : L) : PowerSeries L :=
  PowerSeries.subst (C (c / 2) * X ^ 2 : PowerSeries L) (PowerSeries.exp L)

@[simp] theorem sigmaExp_constantCoeff (c : L) :
    constantCoeff (sigmaExp c) = 1 := by
  let g := (C (c / 2) * X ^ 2 : PowerSeries L)
  have hg : constantCoeff g = 0 := by simp [g]
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hz : constantCoeff (PowerSeries.subst g (PowerSeries.exp L - 1) : PowerSeries L) = 0 :=
    constantCoeff_subst_eq_zero hg _ (by simp [constantCoeff_exp])
  rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero] at hz
  rw [coe_substAlgHom hs] at hz
  exact hz

theorem sigmaExp_derivative (c : L) :
    derivative (sigmaExp c) = C c * X * sigmaExp c := by
  let g := (C (c / 2) * X ^ 2 : PowerSeries L)
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' (by simp [g])
  have hc : C (c / 2) * 2 = (C c : PowerSeries L) := by
    have h : c / 2 * 2 = c := div_mul_cancel₀ c (by norm_num)
    simpa only [map_mul, map_ofNat] using congrArg (C : L →+* PowerSeries L) h
  have hd : derivative g = C c * X := by
    unfold g
    rw [Derivation.leibniz, derivative_C, derivative_pow, derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    rw [← mul_assoc, hc]
  unfold sigmaExp
  rw [derivative_subst hs, derivative_exp, hd, mul_comm]

end Q484.Signed

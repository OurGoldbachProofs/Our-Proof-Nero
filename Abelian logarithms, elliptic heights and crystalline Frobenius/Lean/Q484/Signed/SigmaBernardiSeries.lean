import Q484.Signed.SigmaBernardi

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- Primitive with zero constant term in the formal logarithm parameter. -/
noncomputable def bernardiPrimitive (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => coeff k f / ((k : K) + 1)

@[simp] theorem bernardiPrimitive_zero (f : PowerSeries K) :
    constantCoeff (bernardiPrimitive f) = 0 := by
  simp [← coeff_zero_eq_constantCoeff, bernardiPrimitive]

@[simp] theorem bernardiPrimitive_derivative (f : PowerSeries K) :
    derivative (bernardiPrimitive f) = f := by
  ext k
  rw [coeff_derivative, bernardiPrimitive, coeff_mk]
  have hn : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact div_mul_cancel₀ _ hn

/-- Lines 2306–2310. The input x is the regular part of the
Weierstrass coordinate X⁻²+x. The two primitives vanish at zero. -/
noncomputable def bernardiSeries (x : PowerSeries K) : PowerSeries K :=
  X * subst (bernardiPrimitive (bernardiPrimitive (-x))) (PowerSeries.exp K)

theorem bernardi_series_curvature (x : PowerSeries K) :
    X ^ 2 * sigmaCurv (bernardiSeries x) =
      -(1 + X ^ 2 * x) * (bernardiSeries x) ^ 2 := by
  let t := bernardiPrimitive (bernardiPrimitive (-x))
  let u := subst t (PowerSeries.exp K)
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' (by simp [t])
  have hu : derivative u = u * bernardiPrimitive (-x) := by
    unfold u
    rw [derivative_subst hs, derivative_exp]
    simp only [t, bernardiPrimitive_derivative]
  have hc : sigmaCurv u = -x * u ^ 2 := by
    unfold sigmaCurv
    rw [hu, Derivation.leibniz, hu, bernardiPrimitive_derivative, smul_eq_mul, smul_eq_mul]
    ring
  have hx : sigmaCurv (X : PowerSeries K) = -1 := by simp [sigmaCurv]
  change X ^ 2 * sigmaCurv (X * u) = -(1 + X ^ 2 * x) * (X * u) ^ 2
  rw [sigmaCurv_mul, hx, hc]
  ring

/-- Lines 3802–3816. Substitution by λX includes both chain factors.
This supplies the target curve equation of sigma_isogeny. -/
theorem bernardi_scaled_curvature (x : PowerSeries K) (l : K) :
    X ^ 2 * sigmaCurv (subst (C l * X) (bernardiSeries x)) =
      -(1 + (C l * X) ^ 2 * subst (C l * X) x) *
        (subst (C l * X) (bernardiSeries x)) ^ 2 := by
  let a : PowerSeries K := C l * X
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' (by simp [a])
  have ha : derivative a = C l := by simp [a, Derivation.leibniz, smul_eq_mul]
  have hc (f : PowerSeries K) :
      sigmaCurv (subst a f) = (C l) ^ 2 * subst a (sigmaCurv f) := by
    unfold sigmaCurv
    rw [derivative_subst hs, ha, Derivation.leibniz, derivative_C, derivative_subst hs,
      ha, smul_eq_mul, smul_eq_mul]
    simp only [← coe_substAlgHom hs, map_sub, map_mul, map_pow]
    ring
  have h := congrArg (substAlgHom (R := K) hs) (bernardi_series_curvature x)
  simp only [map_mul, map_pow, map_neg, map_add, map_one, substAlgHom_X] at h
  change X ^ 2 * sigmaCurv (subst a (bernardiSeries x)) =
    -(1 + a ^ 2 * subst a x) * (subst a (bernardiSeries x)) ^ 2
  rw [hc, ← mul_assoc, ← mul_pow, mul_comm X (C l)]
  rw [coe_substAlgHom hs] at h
  exact h

end Q484.Signed

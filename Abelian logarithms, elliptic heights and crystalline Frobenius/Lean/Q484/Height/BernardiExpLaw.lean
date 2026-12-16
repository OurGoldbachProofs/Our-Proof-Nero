import Q484.Signed.SigmaExp

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [Field K] [CharZero K]

theorem bernardi_exp_derivative (c : K) :
    derivative (sigmaExp (2*c)) = C (2*c) * X * sigmaExp (2*c) :=
  sigmaExp_derivative _

private theorem scaled_exp_derivative (c a : K) :
    derivative (rescale a (sigmaExp c)) =
      C c * C a ^ 2 * X * rescale a (sigmaExp c) := by
  have hd (f : PowerSeries K) :
      derivative (rescale a f) = C a * rescale a (derivative f) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative]
    ring
  have hc : rescale a (C c) = C c := by
    ext i
    rw [coeff_rescale, coeff_C]
    split <;> simp_all
  rw [hd, sigmaExp_derivative, map_mul, map_mul, hc, rescale_X]
  ring

private theorem bernardi_ode_zero (a f : PowerSeries K) (h0 : constantCoeff f = 0)
    (hd : derivative f = a*f) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, h0]
    | succ k =>
      have h := congrArg (coeff k) hd
      rw [coeff_derivative, coeff_mul] at h
      have hnz : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      refine (mul_eq_zero.mp (show coeff (k+1) f * ((k : K) + 1) = 0 from ?_)).resolve_right hnz
      rw [h]
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hij
      have he : i + j = k := by simpa using hij
      change coeff i a * coeff j f = 0
      rw [ih j (by omega), mul_zero]

theorem bernardi_exp_law (c u v : K) :
    rescale (u+v) (sigmaExp c) * rescale (u-v) (sigmaExp c) =
      (rescale u (sigmaExp c))^2 * (rescale v (sigmaExp c))^2 := by
  apply sub_eq_zero.mp
  apply bernardi_ode_zero (C c * (2 * C u ^ 2 + 2 * C v ^ 2) * X)
  · have h (a : K) : constantCoeff (rescale a (sigmaExp c)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_zero_eq_constantCoeff,
        sigmaExp_constantCoeff, pow_zero, one_mul]
    simp only [map_sub, map_mul, map_pow, h, one_pow, one_mul, sub_self]
  · simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivative_pow, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, scaled_exp_derivative, map_add]
    ring

end Q484.Height


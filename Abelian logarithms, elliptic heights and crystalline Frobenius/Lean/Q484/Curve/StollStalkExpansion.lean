import Mathlib

namespace Q484.Curve
open PowerSeries
noncomputable section

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (res : R →ₐ[k] k) (D : Derivation k R R)

private def stollTaylorAdd : R →+ PowerSeries k where
  toFun r := PowerSeries.mk fun n => res (D^[n] r) / (n.factorial : k)
  map_zero' := by
    ext n
    have h : D^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [coeff_mk, h, map_zero, zero_div, map_zero]
  map_add' r s := by
    ext n
    have h : D^[n] (r+s) = D^[n] r + D^[n] s := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [map_add, coeff_mk, coeff_mk, coeff_mk, h, map_add, add_div]

private theorem stollTaylorAdd_coeff (r : R) (n : ℕ) :
    coeff n (stollTaylorAdd res D r) = res (D^[n] r) / (n.factorial : k) :=
  coeff_mk n (fun m => res (D^[m] r) / (m.factorial : k))

private theorem stollTaylorAdd_const (r : R) :
    constantCoeff (stollTaylorAdd res D r) = res r := by
  rw [← coeff_zero_eq_constantCoeff, stollTaylorAdd_coeff]
  simp

private theorem stollTaylorAdd_deriv (r : R) :
    derivative (stollTaylorAdd res D r) = stollTaylorAdd res D (D r) := by
  ext n
  rw [coeff_derivative, stollTaylorAdd_coeff, stollTaylorAdd_coeff,
    Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hn : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_comm ((n : k) + 1), ← div_div, div_mul_cancel₀ _ hn]

private theorem stollTaylorAdd_mul (r s : R) :
    stollTaylorAdd res D (r*s) = stollTaylorAdd res D r * stollTaylorAdd res D s := by
  ext n
  induction n generalizing r s with
  | zero => rw [coeff_zero_eq_constantCoeff, map_mul constantCoeff, stollTaylorAdd_const,
      stollTaylorAdd_const, stollTaylorAdd_const, map_mul]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n : k) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, stollTaylorAdd_deriv, D.leibniz,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      stollTaylorAdd_deriv, stollTaylorAdd_deriv, map_add, map_add, map_add,
      ih r (D s), ih s (D r)]

private theorem stollTaylorAdd_algebraMap (c : k) :
    stollTaylorAdd res D (algebraMap k R c) = algebraMap k (PowerSeries k) c := by
  apply PowerSeries.derivative.ext
  · rw [stollTaylorAdd_deriv, D.map_algebraMap, map_zero, Derivation.map_algebraMap]
  · rw [stollTaylorAdd_const, AlgHom.commutes]
    change c = constantCoeff (PowerSeries.C c)
    simp

def stollStalkExpansion : R →ₐ[k] PowerSeries k where
  toFun := stollTaylorAdd res D
  map_add' := map_add _
  map_zero' := map_zero _
  map_mul' := stollTaylorAdd_mul res D
  map_one' := by simpa only [map_one] using stollTaylorAdd_algebraMap res D 1
  commutes' := stollTaylorAdd_algebraMap res D

theorem stollStalkExpansion_coeff (r : R) (n : ℕ) :
    coeff n (stollStalkExpansion res D r) = res (D^[n] r) / (n.factorial : k) :=
  stollTaylorAdd_coeff res D r n

theorem stollStalkExpansion_derivative (r : R) :
    derivative (stollStalkExpansion res D r) = stollStalkExpansion res D (D r) :=
  stollTaylorAdd_deriv res D r

theorem stollStalkExpansion_constant (r : R) :
    constantCoeff (stollStalkExpansion res D r) = res r :=
  stollTaylorAdd_const res D r

theorem stollStalkExpansion_param (π : R) (h : res π = 0) (norm : D π = 1) :
    stollStalkExpansion res D π = X := by
  apply PowerSeries.derivative.ext
  · rw [stollStalkExpansion_derivative, norm, map_one, derivative_X]
  · rw [stollStalkExpansion_constant, h, constantCoeff_X]

end
end Q484.Curve

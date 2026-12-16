import Mathlib

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

private theorem sigma_euler (a : ℕ) (u : PowerSeries K) :
    X * derivative (X ^ a * u) =
      X ^ a * (C (a : K) * u + X * derivative u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_X, Nat.cast_succ, map_add, map_one]
    linear_combination X * ih

/-- For R = (X^a u)/(X^b), the first equality defines L = X R'/R
by clearing denominators. Then X L' - L is X² (R'/R)'. -/
theorem sigma_pole_expansion (a b : ℕ) (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) :
    ∃ L : PowerSeries K,
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      X * derivative L - L =
        -C ((a : K) - b) + X ^ 2 * derivative (derivative u * u⁻¹) := by
  refine ⟨C ((a : K) - b) + X * (derivative u * u⁻¹), ?_, ?_⟩
  · have hb := sigma_euler b (1 : PowerSeries K)
    have hone : derivative (1 : PowerSeries K) = 0 := by
      simpa using (PowerSeries.derivative_C (1 : K))
    simp only [mul_one, hone, mul_zero, add_zero] at hb
    rw [map_sub]
    linear_combination
      -(X ^ b) * sigma_euler a u + (X ^ a * u) * hb +
      (X * X ^ a * X ^ b * derivative u) * PowerSeries.mul_inv_cancel u hu
  · simp only [map_add, derivative_C, zero_add, Derivation.leibniz, smul_eq_mul,
      derivative_X, mul_one]
    ring

theorem sigma_pole_coeff (m : K) (v : PowerSeries K) :
    constantCoeff (-C m + X ^ 2 * v) = -m ∧ coeff 1 (-C m + X ^ 2 * v) = 0 := by
  simp [coeff_X_pow_mul']

/-- In translated log coordinates xf denotes X² λ² x(fP), xi denotes
X² x_i(P). The two multiplicities are those of f*O and O. -/
theorem sigma_poles_cancel (a b n e d : ℕ) (hm : a + 2*n*d = b + 2*e)
    (xf xi vf vi v : PowerSeries K)
    (hf : xf = C (e : K) + X ^ 2 * vf) (hi : xi = C (d : K) + X ^ 2 * vi) :
    -2 * xf + 2 * C (n : K) * xi - (-C ((a : K) - b) + X ^ 2 * v) =
      X ^ 2 * (-2 * vf + 2 * C (n : K) * vi - v) := by
  have h : (a : K) + 2*n*d = b + 2*e := by simpa using congrArg (fun i : ℕ => (i : K)) hm
  have hc := congrArg (C : K →+* PowerSeries K) h
  simp only [map_add, map_mul, map_ofNat] at hc
  rw [hf, hi, map_sub]
  linear_combination hc

end Q484.Signed

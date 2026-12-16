import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base c : ℕ} {v L : PowerSeries F}

theorem CMFactorial.log (h : CMFactorial base c (X^2 * v))
    (h₀ : constantCoeff L = 0) (h₁ : constantCoeff (derivative L) = 0)
    (he : derivative (derivative L) = v) : CMFactorial base (c+1) L := by
  have hl : coeff 1 L = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h₁
    simpa using h₁
  intro n
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff, h₀, mul_zero]
    exact isIntegral_zero
  | 1 =>
    rw [hl, mul_zero]
    exact isIntegral_zero
  | n+2 =>
    have hn := h (n+2)
    rw [coeff_X_pow_mul, ← he, coeff_derivative, coeff_derivative] at hn
    have hd : (c*(n+2)).factorial * ((n+2)*(n+1)) ∣ ((c+1)*(n+2)).factorial := by
      rw [Nat.add_mul c, Nat.one_mul]
      have hf : (n+2)*(n+1) ∣ (n+2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc]
        exact dvd_mul_right _ _
      exact (mul_dvd_mul_left _ hf).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    obtain ⟨r,hr⟩ := hd
    have hr' : IsIntegral ℤ (r : F) := by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F (r : ℤ)))
    rw [hr]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hn ⊢
    convert hn.mul hr' using 1
    ring

end Q484.Signed

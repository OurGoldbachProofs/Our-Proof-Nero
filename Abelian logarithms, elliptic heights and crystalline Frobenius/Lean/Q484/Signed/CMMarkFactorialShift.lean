import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base c m : ℕ} {P : PowerSeries F}

private theorem shift_nat_integral (a : ℕ) : IsIntegral ℤ (a : F) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F (a : ℤ)))

theorem CMFactorial.shift (h : CMFactorial base c (X^m * P)) (h₀ : constantCoeff P = 1) :
    CMFactorial (base^(m+1)) (c*(m+1)) P := by
  intro n
  cases n with
  | zero =>
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      coeff_zero_eq_constantCoeff, h₀]
    exact isIntegral_one
  | succ n =>
    have hn := h (n+1+m)
    rw [coeff_X_pow_mul] at hn
    have hi : n+1+m ≤ (m+1)*(n+1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨r, hr⟩ := Nat.factorial_dvd_factorial (Nat.mul_le_mul_left c hi)
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_assoc c, hr, Nat.cast_mul, hs, pow_add]
    convert (hn.mul ((shift_nat_integral (F := F) base).pow s)).mul
      (shift_nat_integral (F := F) r) using 1
    ring

theorem CMFactorial.integral (h : CMFactorial base c (derivative P))
    (h₀ : constantCoeff P = 0) : CMFactorial base (c+1) P := by
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, h₀, mul_zero]
    exact isIntegral_zero
  | succ n =>
    have hn := h n
    simp only [coeff_derivative, Nat.cast_succ] at hn
    have hle : c*n+(n+1) ≤ (c+1)*(n+1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
      omega
    have hd : (c*n).factorial * (n+1) ∣ ((c+1)*(n+1)).factorial := by
      have hf : n+1 ∣ (n+1).factorial := by rw [Nat.factorial_succ]; exact dvd_mul_right _ _
      exact (mul_dvd_mul_left (c*n).factorial hf).trans
        ((Nat.factorial_mul_factorial_dvd_factorial_add (c*n) (n+1)).trans
          (Nat.factorial_dvd_factorial hle))
    obtain ⟨r, hr⟩ := hd
    rw [hr, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, pow_succ]
    convert (hn.mul (shift_nat_integral (F := F) base)).mul
      (shift_nat_integral (F := F) r) using 1
    ring

end Q484.Signed

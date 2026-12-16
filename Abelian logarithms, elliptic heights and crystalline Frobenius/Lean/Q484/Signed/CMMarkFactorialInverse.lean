import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base c : ℕ} {P : PowerSeries F}

theorem CMFactorial.inv (h : CMFactorial base c P) (h0 : constantCoeff P = 1) :
    CMFactorial base c P⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv, h0, inv_one]
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
        using (isIntegral_one : IsIntegral ℤ (1 : F))
    rw [if_neg hn, neg_one_mul, mul_neg, Finset.mul_sum]
    apply IsIntegral.neg
    apply IsIntegral.sum
    intro x hx
    split_ifs with hlt
    · have hs : x.1 + x.2 = n := by simpa using hx
      have hp := cm_factorial_mul_term (h x.1) (ih x.2 hlt)
      rw [hs] at hp
      exact hp
    · rw [mul_zero]
      exact (integralClosure ℤ F).zero_mem

theorem CMFactorial.inv_pow (h : CMFactorial base c P) (h0 : constantCoeff P = 1)
    (n : ℕ) : CMFactorial base c (P⁻¹ ^ n) :=
  (h.inv h0).pow n

theorem CMFactorial.unit_zpow (u : (PowerSeries F)ˣ)
    (h : CMFactorial base c (u : PowerSeries F))
    (h0 : constantCoeff (u : PowerSeries F) = 1) (n : ℤ) :
    CMFactorial base c ((u ^ n : (PowerSeries F)ˣ) : PowerSeries F) := by
  have hi : (↑u⁻¹ : PowerSeries F) = (u : PowerSeries F)⁻¹ := by
    calc
      (↑u⁻¹ : PowerSeries F) = (↑u⁻¹ : PowerSeries F) *
          ((u : PowerSeries F) * (u : PowerSeries F)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ (by rw [h0]; exact one_ne_zero), mul_one]
      _ = (u : PowerSeries F)⁻¹ := by
        rw [← mul_assoc, show (↑u⁻¹ : PowerSeries F) * (u : PowerSeries F) = 1 from u.inv_val,
          one_mul]
  cases n with
  | ofNat k =>
    change CMFactorial base c ((u ^ (k : ℤ) : (PowerSeries F)ˣ) : PowerSeries F)
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact h.pow k
  | negSucc k =>
    change CMFactorial base c ((u ^ (-((k+1 : ℕ) : ℤ)) : (PowerSeries F)ˣ) : PowerSeries F)
    rw [zpow_neg, zpow_natCast, ← _root_.inv_pow, Units.val_pow_eq_pow_val, hi]
    exact h.inv_pow h0 _

end Q484.Signed

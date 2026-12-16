import Q484.Signed.CMMarkMixedCoeff
import Q484.Signed.CMMarkHExpRing

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F]

theorem cm_mark_mixed_deriv (b : ℕ → F) (k n : ℕ) :
    (k.factorial : F) * coeff k (cmMarkHDeriv (bSeries b) n) = cmMarkMixed b k n :=
  cm_mark_mixed_coeff b _ (cmMarkHDeriv_zero (bSeries b)) (cmMarkHDeriv_succ (bSeries b)) k n

theorem cm_mark_mixed_series (b : ℕ → F) (k n : ℕ) :
    coeff k (coeff n (cmMarkHSeries (bSeries b))) =
      cmMarkMixed b k n / ((k.factorial : F) * (n.factorial : F)) := by
  have hn : (n.factorial : PowerSeries F) = PowerSeries.C (n.factorial : F) :=
    (map_natCast PowerSeries.C _).symm
  have h := cm_mark_mixed_deriv b k n
  rw [cmMarkHDeriv, hn, coeff_C_mul, ← mul_assoc] at h
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).mpr
  rw [mul_comm]
  exact h

end Q484.Signed

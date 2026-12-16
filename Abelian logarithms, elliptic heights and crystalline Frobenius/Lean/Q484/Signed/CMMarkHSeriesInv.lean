import Q484.Signed.CMMarkMixedDeriv

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F]

theorem cmMarkHKernel_bSeries_neg (b : ℕ → F) :
    cmMarkHKernel (bSeries (-b)) = -cmMarkHKernel (bSeries b) := by
  have hb (i : ℕ) : bSeries (-b) i = -bSeries b i := by
    ext j
    simp [bSeries, neg_div]
  ext n
  cases n <;> simp [cmMarkHKernel, hb, neg_mul]

theorem cmMarkHSeries_mul_of_neg {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra ℚ R] (b d : ℕ → R) (hneg : cmMarkHKernel d = -cmMarkHKernel b) :
    cmMarkHSeries b * cmMarkHSeries d = 1 := by
  have hd : derivative (cmMarkHSeries b * cmMarkHSeries d) = 0 := by
    rw [Derivation.leibniz, cmMarkHSeries_derivative, cmMarkHSeries_derivative,
      hneg, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  have hc (a : ℕ → R) : constantCoeff (cmMarkHSeries a) = 1 := by
    simpa [cmMarkHDeriv] using cmMarkHDeriv_zero a
  ext n : 1
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff, map_mul, hc, hc, one_mul, map_one]
  | succ n =>
    have he := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at he
    have hn : (n : R) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp he).resolve_right hn

theorem cmMarkHSeries_mul_neg (b : ℕ → F) :
    cmMarkHSeries (bSeries b) * cmMarkHSeries (bSeries (-b)) = 1 :=
  by
    letI : CharZero (PowerSeries F) := ⟨by
      intro m n h
      have he := congrArg (constantCoeff (R := F)) h
      rw [map_natCast, map_natCast] at he
      exact Nat.cast_injective (R := F) he⟩
    exact cmMarkHSeries_mul_of_neg _ _ (cmMarkHKernel_bSeries_neg b)

end Q484.Signed


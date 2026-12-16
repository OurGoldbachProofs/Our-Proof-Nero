import Mathlib

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [Field K]

theorem sigma_laurent_shift (f : LaurentSeries K) (n : ℕ) (i : ℤ) :
    (algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * f).coeff i =
      f.coeff (i - n) := by
  have hx : algebraMap (PowerSeries K) (LaurentSeries K) X =
      HahnSeries.single (1 : ℤ) (1 : K) := by
    change ((X : PowerSeries K) : LaurentSeries K) = _
    ext j
    rw [PowerSeries.coeff_coe]
    by_cases hj : j = 1
    · subst j
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs with h
      · rfl
      · have hn : j.natAbs ≠ 1 := by omega
        simp [PowerSeries.coeff_X, hn, Ne.symm hn]
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, mul_assoc, hx, HahnSeries.coeff_single_mul, one_mul, ih]
    congr 1
    omega

theorem sigma_laurent_deriv_iff (n : ℕ) (u : PowerSeries K) (f g : LaurentSeries K)
    (hf : algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * f =
      algebraMap (PowerSeries K) (LaurentSeries K) u) :
    (∀ i : ℤ, g.coeff i = ((i+1 : ℤ) : K) * f.coeff (i+1)) ↔
      algebraMap (PowerSeries K) (LaurentSeries K) (X^(n+1)) * g =
      algebraMap (PowerSeries K) (LaurentSeries K) (X * derivative u - C (n : K) * u) := by
  have e (j : ℤ) : f.coeff (j - n) = (u : LaurentSeries K).coeff j := by
    rw [← sigma_laurent_shift, hf] <;> rfl
  have d (j : ℤ) :
      ((X * derivative u - C (n : K) * u : PowerSeries K) : LaurentSeries K).coeff j =
        ((j - n : ℤ) : K) * (u : LaurentSeries K).coeff j := by
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs with h
    · rw [mul_zero]
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      rw [show (m : ℤ).natAbs = m by omega, map_sub, coeff_C_mul]
      cases m with
      | zero => simp
      | succ m =>
        rw [coeff_succ_X_mul, coeff_derivative]
        push_cast
        ring
  constructor
  · intro hg
    ext j
    rw [sigma_laurent_shift, hg, show j - ((n+1 : ℕ) : ℤ) + 1 = j - n by omega, e]
    exact (d j).symm
  · intro hg i
    have h := congrArg (fun x : LaurentSeries K => x.coeff (i + 1 + n)) hg
    change (algebraMap (PowerSeries K) (LaurentSeries K) (X^(n+1)) * g).coeff (i + 1 + n) =
      ((X * derivative u - C (n : K) * u : PowerSeries K) : LaurentSeries K).coeff (i + 1 + n) at h
    rw [sigma_laurent_shift, d, ← e, add_sub_cancel_right,
      show i + 1 + n - ((n+1 : ℕ) : ℤ) = i by omega] at h
    exact h

end Q484.Signed


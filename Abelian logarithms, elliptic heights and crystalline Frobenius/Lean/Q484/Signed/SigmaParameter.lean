import Q484.Signed.SigmaEven

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

private theorem sigma_pow_parity {t : PowerSeries K} (ht : constantCoeff t = 0)
    (n : ℕ) (ih : ∀ i < n, i % 2 = 0 → coeff i t = 0) (j i : ℕ)
    (hi : i ≤ n) (hj : j ≠ 1 ∨ i < n) (hp : i % 2 ≠ j % 2) :
    coeff i (t ^ j) = 0 := by
  induction j generalizing i with
  | zero =>
    have h : i ≠ 0 := by omega
    simp [coeff_one, h]
  | succ j h =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a,b⟩ hab
    have hs : a + b = i := by simpa using hab
    by_cases hb : b = 0
    · simp [hb, coeff_zero_eq_constantCoeff, ht]
    by_cases ha : a = 0
    · subst a
      by_cases hj0 : j = 0
      · subst j
        rw [ih b (by omega) (by omega), mul_zero]
      simp [coeff_zero_eq_constantCoeff, ht, zero_pow hj0]
    by_cases he : b % 2 = 0
    · rw [ih b (by omega) he, mul_zero]
    rw [h a (by omega) (Or.inr (by omega)) (by omega), zero_mul]

/-- Oddness of the inverse parameter follows coefficient by coefficient.
The linear coefficient is allowed to be non-normalized. -/
theorem sigma_parameter (L t : PowerSeries K) (l : K)
    (ht : constantCoeff t = 0) (hl : coeff 1 L ≠ 0)
    (ho : ∀ i : ℕ, i % 2 = 0 → coeff i L = 0)
    (hc : PowerSeries.subst t L = C l * X) :
    ∃ u : PowerSeries K, t = X * u ∧ sigmaEven u ∧ constantCoeff u = l / coeff 1 L := by
  have hs := HasSubst.of_constantCoeff_zero' ht
  have he (n : ℕ) (hn : n % 2 = 0) : coeff n t = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := congrArg (coeff n) hc
      rw [coeff_subst' hs, finsum_eq_single _ 1, pow_one, smul_eq_mul,
        coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero] at h
      · exact (mul_eq_zero.mp h).resolve_left hl
      · intro j hj
        by_cases hp : j % 2 = 0
        · rw [ho j hp, zero_smul]
        rw [sigma_pow_parity ht n ih j n le_rfl (Or.inl hj) (by omega), smul_zero]
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr ht
  refine ⟨u, hu, ?_, ?_⟩
  · intro n hn
    rw [Nat.odd_iff] at hn
    have h := he (n + 1) (by omega)
    simpa [hu, coeff_succ_X_mul] using h
  · have h := congrArg (coeff 1) hc
    rw [coeff_subst' hs, finsum_eq_single _ 1, pow_one, smul_eq_mul, hu,
      coeff_C_mul] at h
    · apply (eq_div_iff hl).mpr
      rw [mul_comm]
      simpa [coeff_X, coeff_zero_eq_constantCoeff] using h
    · intro j hj
      by_cases h0 : j = 0
      · rw [ho j (by omega), zero_smul]
      rw [hu, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

theorem sigma_log_odd [CharZero K] {L : PowerSeries K} (h0 : constantCoeff L = 0)
    (hd : sigmaEven (derivative L)) : ∀ i : ℕ, i % 2 = 0 → coeff i L = 0 := by
  intro i hi
  cases i with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h0
  | succ i =>
    have h := hd i (Nat.odd_iff.mpr (by omega))
    rw [coeff_derivative] at h
    simpa [show (i : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i] using h

end Q484.Signed

import Q484.Signed.SigmaExp

namespace Q484.Signed
open PowerSeries

variable {L : Type*} [NormedField L] [CharZero L]

theorem sigmaExp_even (c x : L) (n : ℕ) :
    coeff (2 * n) (sigmaExp c) * x ^ (2 * n) =
      (n.factorial : L)⁻¹ * (c * x ^ 2 / 2) ^ n := by
  have hs : HasSubst (C (c / 2) * X ^ 2 : PowerSeries L) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  unfold sigmaExp
  rw [coeff_subst' hs, finsum_eq_single _ n]
  · rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow_self,
      coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div,
      pow_mul x, show c * x ^ 2 / 2 = c / 2 * x ^ 2 by ring, mul_pow]
    ring
  · intro j hj
    rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero, smul_zero]

theorem sigmaExp_odd (c : L) (n : ℕ) :
    coeff (2 * n + 1) (sigmaExp c) = 0 := by
  have hs : HasSubst (C (c / 2) * X ^ 2 : PowerSeries L) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  unfold sigmaExp
  rw [coeff_subst' hs]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow,
    ite_eq_right (by omega), mul_zero, smul_zero]

theorem sigmaExp_tsum (c x : L) :
    (∑' n : ℕ, coeff n (sigmaExp c) * x ^ n) = NormedSpace.exp (c * x ^ 2 / 2) := by
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro i j h
    dsimp at h
    omega
  have h : Function.support (fun n : ℕ => coeff n (sigmaExp c) * x ^ n) ⊆
      Set.range (fun n : ℕ => 2 * n) := by
    intro n hn
    by_cases he : n = 2 * (n / 2)
    · exact ⟨n / 2, he.symm⟩
    · have ho : n = 2 * (n / 2) + 1 := by omega
      change coeff n (sigmaExp c) * x ^ n ≠ 0 at hn
      rw [ho, sigmaExp_odd, zero_mul] at hn
      exact (hn rfl).elim
  rw [← hi.tsum_eq h, NormedSpace.exp_eq_tsum L]
  exact tsum_congr (fun n => sigmaExp_even c x n)

/-- Evaluate only at a point of absolute convergence. The Cauchy product
groups terms with fixed total degree. -/
theorem sigma_evaluation [CompleteSpace L] {A B : PowerSeries L} {c x a b : L}
    (h : A = sigmaExp c * B)
    (ha : HasSum (fun n : ℕ => coeff n A * x ^ n) a)
    (hb : HasSum (fun n : ℕ => coeff n B * x ^ n) b)
    (hu : Summable (fun n : ℕ => ‖coeff n (sigmaExp c) * x ^ n‖))
    (hv : Summable (fun n : ℕ => ‖coeff n B * x ^ n‖)) :
    a = NormedSpace.exp (c * x ^ 2 / 2) * b := by
  rw [← ha.tsum_eq, ← hb.tsum_eq, ← sigmaExp_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv, h]
  apply tsum_congr
  intro n
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1 + p.2 = n := by simpa using hp
  rw [← he, pow_add]
  ring

end Q484.Signed

import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base c : ℕ} {P : PowerSeries F}

theorem cm_mark_exp_coeff (h0 : constantCoeff P = 0) (n : ℕ) :
    coeff n ((PowerSeries.exp F).subst P) =
      ∑ k ∈ Finset.range (n+1), coeff n (P^k) / (k.factorial : F) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have he (k : ℕ) : coeff k (PowerSeries.exp F) • coeff n (P^k) =
      coeff n (P^k) / (k.factorial : F) := by
    rw [coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv,
      mul_comm]
  simp only [he]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change k ∈ Finset.range (n+1)
  rw [Finset.mem_range]
  by_contra! h
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  apply hk
  simp [hu, mul_pow, coeff_X_pow_mul', show ¬ k ≤ n by omega]

theorem CMFactorial.exp (h : CMFactorial base c P) (h0 : constantCoeff P = 0) :
    CMFactorial base (c+1) ((PowerSeries.exp F).subst P) := by
  intro n
  rw [cm_mark_exp_coeff h0, Finset.mul_sum]
  apply (integralClosure ℤ F).sum_mem
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hd : (c*n).factorial * k.factorial ∣ ((c+1)*n).factorial := by
    rw [Nat.add_mul, one_mul]
    exact dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
      (Nat.factorial_dvd_factorial (Nat.add_le_add_left hkn _))
  obtain ⟨r,hr⟩ := hd
  have hi : IsIntegral ℤ (r : F) := (integralClosure ℤ F).natCast_mem r
  have hc : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hr, Nat.cast_mul, Nat.cast_mul,
    show (base:F)^n * (((c*n).factorial : F) * (k.factorial : F) * (r:F)) *
        (coeff n (P^k) / (k.factorial : F)) =
      ((base:F)^n * ((c*n).factorial : F) * coeff n (P^k)) * (r:F) by
        field_simp
        <;> ring]
  exact (h.pow k n).mul hi

end Q484.Signed

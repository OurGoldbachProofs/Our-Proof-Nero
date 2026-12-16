import Mathlib

namespace Q484.Signed

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem signed_initial_form
    (s : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → K)
    (d : Fin 2 →₀ ℕ) (hd : d ∈ s) (hc : c d ≠ 0)
    (he : ∀ i ∈ s, i 0 + i 1 = d 0 + d 1)
    (a b : L) (hb : b ≠ 0) (ht : Transcendental K (a / b)) :
    (∑ i ∈ s, algebraMap K L (c i) * (a ^ i 0 * b ^ i 1)) ≠ 0 := by
  classical
  let q : Polynomial K := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i 0
  have hq : q.coeff (d 0) = c d := by
    unfold q
    have hsum (t : Finset (Fin 2 →₀ ℕ)) :
        (∑ i ∈ t, Polynomial.C (c i) * Polynomial.X ^ i 0).coeff (d 0) =
          ∑ i ∈ t, (Polynomial.C (c i) * Polynomial.X ^ i 0).coeff (d 0) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => rw [Finset.sum_insert hi, Polynomial.coeff_add, ih, Finset.sum_insert hi]
    rw [hsum, Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro i hi hne
      have h : i 0 ≠ d 0 := by
        intro h0
        apply hne
        have h1 := he i hi
        ext j
        fin_cases j
        · exact h0
        · exact Nat.add_left_cancel (h0 ▸ h1 : d 0 + i 1 = d 0 + d 1)
      simp [Polynomial.coeff_C_mul_X_pow, h, Ne.symm h]
  have hn : Polynomial.aeval (a / b) q ≠ 0 := by
    intro hz
    apply ht
    refine ⟨q, ?_, hz⟩
    intro h
    exact hc (by simpa [h] using hq.symm)
  convert mul_ne_zero hn (pow_ne_zero (d 0 + d 1) hb) using 1
  unfold q
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← he i hi,
    pow_add, div_pow]
  field_simp

-- §8, lines 3629–3639. The two factors u are what remains after
-- extracting the common X-power from the two signed series.
theorem signed_series_independent
    (u : Fin 2 → PowerSeries L) (m : ℕ) (hm : 0 < m)
    (hb : constantCoeff (u 1) ≠ 0)
    (ht : Transcendental K (constantCoeff (u 0) / constantCoeff (u 1))) :
    AlgebraicIndependent K (fun i => X ^ m * u i) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  let w : (Fin 2 →₀ ℕ) → ℕ := fun i => i 0 + i 1
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image p.support w
    (MvPolynomial.support_nonempty.mpr hne)
  have hsum := congrArg (coeff (m * w d) : PowerSeries L →ₗ[L] L) hp
  rw [p.as_sum] at hsum
  rw [map_sum, map_sum, map_zero] at hsum
  apply signed_initial_form (p.support.filter fun i => w i = w d)
    (fun i => p.coeff i) d (Finset.mem_filter.mpr ⟨hd, rfl⟩)
    (MvPolynomial.mem_support_iff.mp hd)
    (fun _ hi => (Finset.mem_filter.mp hi).2) _ _ hb ht
  rw [Finset.sum_filter]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, mul_pow, mul_pow]
  have hfac (z : PowerSeries L) :
      z * (((X : PowerSeries L) ^ m) ^ i 0 * u 0 ^ i 0 *
        ((X ^ m) ^ i 1 * u 1 ^ i 1)) =
        z * (u 0 ^ i 0 * u 1 ^ i 1) * X ^ (m * w i) := by
    simp only [w, Nat.mul_add, pow_add, pow_mul]
    ring

  rw [hfac]
  split_ifs with h
  · rw [h, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
    simp [IsScalarTower.algebraMap_apply K L (PowerSeries L)]
  · rw [coeff_mul_X_pow', ite_eq_right (not_le.mpr
      (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmin i hi) (Ne.symm h)) hm))]

theorem signed_series_of_order
    (f : Fin 2 → PowerSeries L) (m : ℕ) (hm : 0 < m)
    (ho : ∀ i, (f i).order = m)
    (hb : coeff m (f 1) ≠ 0)
    (ht : Transcendental K (coeff m (f 0) / coeff m (f 1))) :
    AlgebraicIndependent K f := by
  have hd : ∀ i, X ^ m ∣ f i := fun i =>
    by simpa [ho i] using (X_pow_order_dvd : X ^ (f i).order.toNat ∣ f i)
  choose u hu using hd
  have hc (i : Fin 2) : coeff m (f i) = constantCoeff (u i) := by
    rw [hu i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
  rw [hc] at hb
  rw [hc, hc] at ht
  rw [show f = fun i => X ^ m * u i from funext hu]
  exact signed_series_independent u m hm hb ht

end Q484.Signed




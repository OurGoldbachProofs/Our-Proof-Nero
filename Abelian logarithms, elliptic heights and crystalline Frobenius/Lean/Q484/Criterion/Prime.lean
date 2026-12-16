import Mathlib

namespace Q484.Criterion

/-- Separation in the conditioning argument, with denominators cleared. -/
theorem primeFraction_separation {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (j k : ℤ) (hj : ¬ (q : ℤ) ∣ j) :
    1 ≤ ‖(j : ℂ) / q - (k : ℂ) / r‖ * q * r := by
  have hd : j * (r : ℤ) - k * (q : ℤ) ≠ 0 := by
    intro h
    have hdiv : (q : ℤ) ∣ j * (r : ℤ) := by
      rw [sub_eq_zero.mp h]
      exact dvd_mul_left _ _
    have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hqr : (q : ℤ) ∣ (r : ℤ) := (hp.dvd_or_dvd hdiv).resolve_left hj
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (by exact_mod_cast hqr))
  have hbound : (1 : ℝ) ≤ |((j * (r : ℤ) - k * (q : ℤ) : ℤ) : ℝ)| := by
    have hh : (1 : ℤ) ≤ |j * (r : ℤ) - k * (q : ℤ)| := by
      have := abs_pos.mpr hd
      omega
    exact_mod_cast hh
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have he : ((j : ℂ) / q - (k : ℂ) / r) * q * r =
      (((j * (r : ℤ) - k * (q : ℤ) : ℤ) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hn := congrArg norm he
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] at hn
  exact hn.symm ▸ hbound

/-- One prime avoids every exceptional approximation at once.
The asymptotic supply of primes and the scale inequality are upstream inputs. -/
theorem exists_avoiding_prime {ι : Type*} (pool : Finset ℕ) (indices : Finset ι)
    (z : ι → ℂ) (ε : ℝ) (hp : ∀ q ∈ pool, Nat.Prime q)
    (hscale : ∀ q ∈ pool, ∀ r ∈ pool, q ≠ r → 2 * ε * q * r ≤ 1)
    (hcard : indices.card < pool.card) :
    ∃ q ∈ pool, ∀ i ∈ indices, ∀ j : ℤ, ¬ (q : ℤ) ∣ j →
      ε ≤ ‖(j : ℂ) / q + z i‖ := by
  classical
  by_contra! bad
  obtain ⟨q₀, h₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have : Nonempty ι := ⟨(bad q₀ h₀).choose⟩
  choose! f hf a ha hclose using bad
  apply (not_le.mpr hcard)
  apply Finset.card_le_card_of_injOn f
  · exact fun q hq => hf q hq
  intro q hq r hr heq
  by_contra hne
  have hq' := hp q hq
  have hr' := hp r hr
  have hdist : ‖(a q : ℂ) / q - (a r : ℂ) / r‖ < 2 * ε := by
    have hu := hclose q hq
    rw [heq] at hu
    rw [← add_sub_add_right_eq_sub _ _ (z (f r)), two_mul]
    exact lt_of_le_of_lt (norm_sub_le _ _) (add_lt_add hu (hclose r hr))
  have hlt := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hdist (Nat.cast_pos.mpr hq'.pos : (0 : ℝ) < q))
    (Nat.cast_pos.mpr hr'.pos : (0 : ℝ) < r)
  exact (not_lt_of_ge (primeFraction_separation hq' hr' hne (a q) (a r) (ha q hq)))
    (hlt.trans_le (hscale q hq r hr hne))

end Q484.Criterion

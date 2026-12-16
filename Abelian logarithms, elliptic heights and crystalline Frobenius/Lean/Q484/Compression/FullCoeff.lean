import Q484.Compression.SubstitutionInverse

namespace Q484.Compression
open MvPolynomial

variable {σ : Type*} {full : Set σ} {m : ℕ} {e : σ →₀ ℕ}
  {p q : MvPolynomial σ ℂ}

/-- Testing against every multiplier makes the coefficient condition an ideal. -/
private def coeffAnnihilator (e : σ →₀ ℕ) : Ideal (MvPolynomial σ ℂ) where
  carrier := {p | ∀ r : MvPolynomial σ ℂ, (r * p).coeff e = 0}
  zero_mem' := by intro r; simp
  add_mem' := by
    intro a b ha hb r
    simp [mul_add, ha r, hb r]
  smul_mem' := by
    intro a b hb r
    rw [smul_eq_mul, ← mul_assoc]
    exact hb (r * a)

theorem fullPowerIdeal_coeff_zero (he : ∀ x ∈ full, e x < m)
    (hp : p ∈ fullPowerIdeal full m) : p.coeff e = 0 := by
  classical
  have hle : fullPowerIdeal full m ≤ coeffAnnihilator e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩ r
    have hn : ¬ Finsupp.single x m ≤ e := by
      intro h
      exact (he x hx).not_ge (by simpa using h x)
    change (r * X x ^ m).coeff e = 0
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg hn]
  have h : ∀ r : MvPolynomial σ ℂ, (r * p).coeff e = 0 := hle hp
  simpa using h 1

theorem fullPowerIdeal_coeff_eq (he : ∀ x ∈ full, e x < m)
    (h : Ideal.Quotient.mk (fullPowerIdeal full m) p =
      Ideal.Quotient.mk (fullPowerIdeal full m) q) :
    p.coeff e = q.coeff e := by
  have hp : p - q ∈ fullPowerIdeal full m := Ideal.Quotient.eq.mp h
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using fullPowerIdeal_coeff_zero he hp)

end Q484.Compression

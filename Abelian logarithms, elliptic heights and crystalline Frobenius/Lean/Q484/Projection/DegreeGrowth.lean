import Q484.Arch.Polydisc

open MvPolynomial

namespace Q484.Projection

variable {σ : Type*} [Fintype σ]

/-- Coefficient extraction on the distinguished boundary of a polydisc
of arbitrary nonnegative radius. -/
theorem coeff_mul_pow_le (f : MvPolynomial σ ℂ) (k : σ →₀ ℕ) (r B : ℝ)
    (hr : 0 ≤ r)
    (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = r) → ‖eval z f‖ ≤ B) :
    ‖f.coeff k‖ * r ^ (k.sum fun _ n => n) ≤ B := by
  classical
  let p : MvPolynomial σ ℂ := ∑ d ∈ f.support,
    monomial d (f.coeff d * (r : ℂ) ^ (d.sum fun _ n => n))
  have hp : p.coeff k = f.coeff k * (r : ℂ) ^ (k.sum fun _ n => n) := by
    dsimp only [p]
    rw [coeff_sum]
    by_cases hk : k ∈ f.support
    · simp [coeff_monomial, hk]
    · simp [coeff_monomial, hk, notMem_support_iff.mp hk]
  have ht : ‖p.coeff k‖ ≤ B := by
    apply Q484.Arch.polydisc_coeff_le
    intro z hz
    have he : eval z p = eval (fun i => (r : ℂ) * z i) f := by
      dsimp only [p]
      rw [map_sum, eval_eq (fun i => (r : ℂ) * z i)]
      apply Finset.sum_congr rfl
      intro d _
      rw [eval_monomial]
      simp only [Finsupp.sum, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        ← Finset.prod_pow_eq_pow_sum, mul_assoc]
    rw [he]
    exact h _ (fun i => by simp [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr])
  simpa only [hp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr] using ht

/-- In the trace estimate a uniform polynomial growth bound on the tori
with radii at least one forces the corresponding total degree bound. -/
theorem totalDegree_le_of_growth (f : MvPolynomial σ ℂ) (C : ℝ) (D : ℕ)
    (h : ∀ r : ℝ, 1 ≤ r → ∀ z : σ → ℂ, (∀ i, ‖z i‖ = r) →
      ‖eval z f‖ ≤ C * r ^ D) : f.totalDegree ≤ D := by
  rw [totalDegree, Finset.sup_le_iff]
  intro k hk
  change (k.sum fun _ n => n) ≤ D
  by_contra! hlt
  have hc : 0 < ‖f.coeff k‖ := norm_pos_iff.mpr (mem_support_iff.mp hk)
  let r := max 1 (C / ‖f.coeff k‖ + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hbig : C < ‖f.coeff k‖ * r := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hpow : r ^ (D + 1) ≤ r ^ (k.sum fun _ n => n) :=
    pow_le_pow_right₀ hr hlt
  have hcauchy := coeff_mul_pow_le f k r _ hr'.le (h r hr)
  have hb := (mul_le_mul_of_nonneg_left hpow hc.le).trans hcauchy
  rw [pow_succ, mul_comm (r ^ D), ← mul_assoc] at hb
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hbig (pow_pos hr' D))

end Q484.Projection

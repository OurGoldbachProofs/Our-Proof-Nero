import Q484.Compression.PhaseSub

namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [DecidableEq σ] (full : Finset σ) (a : σ → ℂ)

theorem phaseLinear_zero :
    (∑ i ∈ full, C (a i) * X i : MvPolynomial σ ℂ).coeff 0 = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  have h : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := by simp
  simp [coeff_C_mul, MvPolynomial.X, coeff_monomial, h]

theorem phaseLinear_support (d : σ →₀ ℕ)
    (hd : d ∈ (∑ i ∈ full, C (a i) * X i : MvPolynomial σ ℂ).support)
    (x : σ) (hx : x ∉ full) : d x = 0 := by
  by_contra h
  apply (MvPolynomial.mem_support_iff.mp hd)
  rw [coeff_sum]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hix : x ≠ i := fun e => hx (e.symm ▸ hi)
  have hne : d ≠ Finsupp.single i 1 := by
    intro he
    apply h
    rw [he, Finsupp.single_eq_of_ne hix]
  simp [coeff_C_mul, MvPolynomial.X, coeff_monomial, Ne.symm hne]

theorem phaseCoupling_support (p : MvPolynomial σ ℂ)
    (hp : ∀ d ∈ p.support, ∀ x ∉ full, d x = 0)
    (n : ℕ) (w : ℕ → ℂ) (d : σ →₀ ℕ)
    (hd : d ∈ (phaseCoupling n w p).support) (x : σ) (hx : x ∉ full) :
    d x = 0 := by
  have hk (k : ℕ) : ∀ t : σ →₀ ℕ, t x ≠ 0 → (p ^ k).coeff t = 0 := by
    induction k with
    | zero =>
      intro t ht
      have hne : t ≠ 0 := fun e => ht (by rw [e]; rfl)
      simp [coeff_one, Ne.symm hne]
    | succ k ih =>
      intro t ht
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨u,v⟩ huv
      by_cases hv : v ∈ p.support
      · have he : u + v = t := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hu : u x ≠ 0 := by
          intro hz
          apply ht
          rw [← he, Finsupp.add_apply, hz, hp v hv x hx, zero_add]
        rw [ih u hu, zero_mul]
      · rw [show p.coeff v = 0 from Finsupp.notMem_support_iff.mp hv, mul_zero]
  by_contra h
  apply MvPolynomial.mem_support_iff.mp hd
  rw [phaseCoupling, coeff_sum]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [coeff_C_mul, hk k d h, mul_zero]

theorem phaseCoupling_linear_support (n : ℕ) (w : ℕ → ℂ) :
    ∀ d ∈ (phaseCoupling n w (∑ i ∈ full, C (a i) * X i)).support,
      ∀ x ∉ full, d x = 0 :=
  phaseCoupling_support full _ (phaseLinear_support full a) n w

end Q484.Compression

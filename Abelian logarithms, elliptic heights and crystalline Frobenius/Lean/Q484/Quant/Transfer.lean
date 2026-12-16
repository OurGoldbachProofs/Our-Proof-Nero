import Q484.Quant.Norm

namespace Q484.Quant
open MvPolynomial

variable {ι K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  [Fintype (K →ₐ[ℚ] L)]

/-- Evaluate the descended norm at the chosen place. -/
theorem conjugateProduct_eval {M : Type*} [Field M]
    (e : L →+* M) (l : ι → M) (q : MvPolynomial ι ℤ) (f : MvPolynomial ι K)
    (he : MvPolynomial.map (algebraMap ℤ L) q =
      ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f) :
    eval l (MvPolynomial.map (algebraMap ℤ M) q) =
      ∏ σ : K →ₐ[ℚ] L, eval l (MvPolynomial.map (e.comp σ.toRingHom) f) := by
  rw [conjugateProduct_transport e q f he, map_prod]

theorem conjugateProduct_coeff_abs (e : L →+* ℂ)
    (q : MvPolynomial ι ℤ) (f : MvPolynomial ι K)
    (he : MvPolynomial.map (algebraMap ℤ L) q =
      ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f) (m : ι →₀ ℕ) :
    ‖(∏ σ : K →ₐ[ℚ] L, MvPolynomial.map (e.comp σ.toRingHom) f).coeff m‖ =
      |(q.coeff m : ℝ)| := by
  rw [← conjugateProduct_transport e q f he, coeff_map]
  simp

end Q484.Quant

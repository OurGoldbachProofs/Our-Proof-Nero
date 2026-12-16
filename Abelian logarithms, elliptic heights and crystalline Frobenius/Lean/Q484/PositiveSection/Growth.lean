import Q484.PositiveSection.Character

namespace Q484.PositiveSection
variable {I V G : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)

include ker in
theorem character_bound (m : I → ℤ) {R C η : ℝ} {d : ℕ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hη : 0 < η)
    (hm : ∀ i, ‖(m i : ℂ)‖ ≤ R) {x : G} {h : ℂ} (hh : η ≤ ‖h‖)
    (z : I → ℂ) (hz : exp (e z) = x) (hb : ∀ i, ‖h ^ d * z i‖ ≤ C) :
    ‖character e exp m x‖ ≤ Real.exp
      (‖(2 * Real.pi * Complex.I : ℂ)‖ * Fintype.card I * C * R * (η ^ d)⁻¹) := by
  rw [← hz, character_exp e exp ker, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  unfold phase
  rw [norm_mul]
  have ht (i : I) : ‖(m i : ℂ) * z i‖ ≤ R * (C / η ^ d) := by
    rw [norm_mul]
    refine mul_le_mul (hm i) ?_ (norm_nonneg _) hR
    apply (le_div_iff₀ (by positivity : 0 < η ^ d)).mpr
    have hi := hb i
    rw [norm_mul, norm_pow, mul_comm] at hi
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hh d) (norm_nonneg _)).trans hi
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ht i)) (norm_nonneg _)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  exact le_of_eq (by ring)

end Q484.PositiveSection

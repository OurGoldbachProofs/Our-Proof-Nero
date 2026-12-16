import Q484.Quant.Support

namespace Q484.Arch
open MvPolynomial

variable {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) (z : σ → ℂ)

theorem support_card : p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Q484.Quant.supportCardBound p le_rfl

theorem support_monomial_mass {W : ℝ} (hW : 1 ≤ W) (hz : ∀ i, ‖z i‖ ≤ W) :
    (∑ a ∈ p.support, ‖∏ i ∈ a.support, z i ^ a i‖) ≤
      ((p.totalDegree : ℝ) + 1) ^ Fintype.card σ * W ^ p.totalDegree := by
  have hc : (p.support.card : ℝ) ≤ ((p.totalDegree : ℝ) + 1) ^ Fintype.card σ := by
    exact_mod_cast support_card p
  calc
    _ ≤ ∑ _a ∈ p.support, W ^ p.totalDegree := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hd : (∑ i ∈ a.support, a i) ≤ p.totalDegree := le_totalDegree ha
      refine le_trans ?_ (pow_le_pow_right₀ hW hd)
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hW) _)

theorem support_eval_error {W ε : ℝ} (hW : 1 ≤ W) (hz : ∀ i, ‖z i‖ ≤ W)
    (hε : 0 ≤ ε) (c : (σ →₀ ℕ) → ℂ) (hc : ∀ a ∈ p.support, ‖c a - p.coeff a‖ ≤ ε) :
    ‖(∑ a ∈ p.support, c a * ∏ i ∈ a.support, z i ^ a i) - eval z p‖ ≤
      ε * (((p.totalDegree : ℝ) + 1) ^ Fintype.card σ * W ^ p.totalDegree) := by
  rw [MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (support_monomial_mass p z hW hz) hε))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc a ha) (norm_nonneg _)

end Q484.Arch

import Q484.Quant.Support

namespace Q484.FourierCut

theorem jet_mass {σ F : Type*} [Fintype σ] [Field F] (q : MvPolynomial σ F)
    {D bits : ℕ} {B R : ℝ} (hd : q.totalDegree ≤ D)
    (hc : ∀ (ψ : F →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ B * Real.exp R + 2 / (2 : ℝ)^bits) :
    ∀ ψ : F →+* ℂ, (∑ j ∈ q.support, ‖ψ (q.coeff j)‖) ≤
      ((D : ℝ) + 1)^Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ)^bits) := by
  intro ψ
  have hcard : (q.support.card : ℝ) ≤ ((D : ℝ) + 1)^Fintype.card σ := by
    exact_mod_cast Q484.Quant.supportCardBound q hd
  refine (Finset.sum_le_sum (s := q.support) (fun j _ => hc ψ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard ((norm_nonneg _).trans (hc ψ 0))

end Q484.FourierCut

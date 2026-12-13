import Mathlib
open Filter Topology
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem weak_reduce (U : H ≃ₗᵢ[ℂ] H) (a L R : ℕ → H) (ζ : ℂ) (hz : ‖ζ‖ = 1)
    (hr : ∀ j, ‖R j‖ ≤ 1)
    (corr : ∀ j n, inner ℂ (a (n+j)) (a n) = star (ζ^j) * inner ℂ (L j) ((U^(2*n)) (R j)))
    (small : ∀ e : H, Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, ‖inner ℂ (L j) e‖) / N) atTop (𝓝 0))
    (e f : H)
    (span : ∀ x : H, U (U x) = x → ∃ b c : ℂ, x = b • e + c • f ∧ ‖b‖ ≤ ‖x‖ ∧ ‖c‖ ≤ ‖x‖)
    (mean : ∀ w : H, ∃ y : H, U (U y)=y ∧ ‖y‖ ≤ ‖w‖ ∧ ∀ x,
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ x ((U ^ (2*n)) w)) atTop (𝓝 (inner ℂ x y))) :
    ∃ c : ℕ → ℂ, (∀ j, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, inner ℂ (a (n+j)) (a n)) atTop (𝓝 (c j))) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖c j‖) atTop (𝓝 0) := by
  choose y fixY bound conv using mean
  refine ⟨fun j => star (ζ^j) * inner ℂ (L j) (y (R j)), ?_, ?_⟩
  · intro j
    refine ((conv (R j) (L j)).const_mul (star (ζ^j))).congr' ?_
    filter_upwards with N
    simp_rw [corr, ← Finset.mul_sum]
    ring
  · have t := (small e).add (small f)
    rw [zero_add] at t
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) t
    rw [← add_div, div_eq_mul_inv, mul_comm _ ((N : ℝ)⁻¹), ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨b,c,eq,hb,hc⟩ := span _ (fixY (R j))
    have hy := (bound (R j)).trans (hr j)
    simp only [norm_mul, norm_star, norm_pow, hz, one_pow, one_mul, eq, inner_add_right, inner_smul_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb.trans hy)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc.trans hy)
#print axioms weak_reduce
end Sym.Average

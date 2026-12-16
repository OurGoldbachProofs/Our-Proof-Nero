import Mathlib

namespace Q484.Compression

/-- The small parameter is chosen before the tangent is perturbed. -/
theorem tangent_precision {A L F target : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hF : 0 ≤ F) (ht : 0 < target) (d K : ℕ) :
    let M := A * (max 1 ((d : ℝ) * (L+1)))^K
    let ε := min 1 target / ((1+M)*(1+F))
    0 < ε ∧ (∀ e : ℝ, 0 ≤ e → e ≤ F * ε →
      e ≤ 1 ∧ A * (max 1 ((d : ℝ) * (L+e)))^K * e ≤ target) := by
  intro M ε
  have hm : 0 ≤ M := by unfold M; positivity
  have hp : 0 < ε := by unfold ε; positivity
  have heq : (1+M) * ((1+F) * ε) = min 1 target := by
    unfold ε
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  refine ⟨hp, ?_⟩
  intro e he hu
  have h₁ : (1+M)*e ≤ min 1 target := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_right (by linarith) hp.le)) (by positivity)
  have h₂ : e ≤ 1 := by
    have hh := h₁.trans (min_le_left _ _)
    nlinarith [mul_nonneg hm he]
  refine ⟨h₂, ?_⟩
  calc
    _ ≤ M * e := by unfold M; gcongr
    _ ≤ (1+M)*e := mul_le_mul_of_nonneg_right (by linarith) he
    _ ≤ target := h₁.trans (min_le_right _ _)

end Q484.Compression

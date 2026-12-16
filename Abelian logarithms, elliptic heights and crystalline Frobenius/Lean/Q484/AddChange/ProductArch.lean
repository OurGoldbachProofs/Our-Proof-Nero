import Mathlib

namespace Q484.AddChange

theorem productArch {L X : Type*} [Field L] (ψ : L →+* ℂ)
    {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G) (s : Finset X) (f : X → L) (k : X → ℕ)
    (hf : ∀ x ∈ s, ‖ψ (f x)‖ ≤ Real.exp (H + k x * G))
    (D A : ℕ) (hD : s.card ≤ D) (hA : (∑ x ∈ s, k x) ≤ A) :
    ‖ψ (∏ x ∈ s, f x)‖ ≤ Real.exp (D * H + A * G) := by
  rw [map_prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) hf).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hH)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hG)

end Q484.AddChange

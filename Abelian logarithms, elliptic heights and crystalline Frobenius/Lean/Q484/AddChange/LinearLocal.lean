import Q484.Smooth.Ideal

namespace Q484.AddChange
open Q484.Smooth
open scoped NumberField

variable {X L : Type*} [Field L] (s : Finset X) (f g : X → L)

theorem linearLocal_clears [NumberField L] {I J : Ideal (𝓞 L)}
    (hf : ∀ i ∈ s, IdealClears I (f i)) (hg : ∀ i ∈ s, IdealClears J (g i)) :
    IdealClears (I * J) (∑ i ∈ s, f i * g i) :=
  IdealClears.sum fun i hi => (hf i hi).mul (hg i hi)

theorem linearLocal_arch (ψ : L →+* ℂ) {H G : ℝ} {N : ℕ}
    (hf : ∀ i ∈ s, ‖ψ (f i)‖ ≤ Real.exp H) (hg : ∀ i ∈ s, ‖ψ (g i)‖ ≤ Real.exp G)
    (hs : s.card ≤ N) :
    ‖ψ (∑ i ∈ s, f i * g i)‖ ≤ Real.exp (H + G + Real.log ((N : ℝ) + 1)) := by
  rw [map_sum, Real.exp_add, Real.exp_log (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, Real.exp (H + G) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_mul, norm_mul, Real.exp_add]
      exact mul_le_mul (hf i hi) (hg i hi) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (Real.exp (H + G))]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans
        (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le

end Q484.AddChange

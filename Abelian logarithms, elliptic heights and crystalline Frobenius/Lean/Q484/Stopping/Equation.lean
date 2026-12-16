import Mathlib

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

noncomputable def integralForm (K : Type*) [Field K] (f : κ → ℤ) :
    (κ → K) →ₗ[K] K where
  toFun x := ∑ i, (f i : K) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem integralForm_apply (K : Type*) [Field K] (f : κ → ℤ) (x : κ → K) :
    integralForm K f x = ∑ i, (f i : K) * x i := rfl

theorem integralForm_rat_complex (f : κ → ℤ) (x : κ → ℚ) :
    integralForm ℂ f (fun i => (x i : ℂ)) = (integralForm ℚ f x : ℂ) := by
  simp only [integralForm_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem integralForm_int_cast (K : Type*) [Field K] (f x : κ → ℤ) :
    integralForm K f (fun i => (x i : K)) = ((∑ i, f i * x i : ℤ) : K) := by
  simp only [integralForm_apply, Int.cast_sum, Int.cast_mul]

theorem integralForm_int_rat (f x : κ → ℤ) :
    integralForm ℚ f (fun i => (x i : ℚ)) = ((∑ i, f i * x i : ℤ) : ℚ) :=
  integralForm_int_cast ℚ f x

theorem integralForm_distance (f : κ → ℤ) {B : ℝ}
    (hf : ∀ i, |(f i : ℝ)| ≤ B) (h v : κ → ℂ) :
    ‖integralForm ℂ f h - integralForm ℂ f v‖ ≤
      (Fintype.card κ : ℝ) * B * ‖h - v‖ := by
  rw [← map_sub, integralForm_apply]
  calc
    _ ≤ ∑ i, ‖(f i : ℂ) * (h - v) i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : κ, B * ‖h - v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      have hi : ‖(f i : ℂ)‖ ≤ B := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact hf i
      exact mul_le_mul hi (norm_le_pi_norm (h - v) i) (norm_nonneg _)
        ((norm_nonneg _).trans hi)
    _ = _ := by simp [mul_assoc]

end Q484.Stopping


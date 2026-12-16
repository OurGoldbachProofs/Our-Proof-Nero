import Q484.Smooth.GlobalFull

namespace Q484.Stopping
open Q484.Smooth

theorem target_norm {k d : ℕ} (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (x y : (Fin k → Fin d) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ a i j, ‖M a i j‖ ≤ B) (g : Fin k → Fin d) :
    ‖globalFullTransform M x g - globalFullTransform M y g‖ ≤
      ‖x - y‖ * ((d : ℝ)^k * B^k) := by
  unfold globalFullTransform
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k → Fin d, B^k * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, norm_mul, norm_prod]
      refine mul_le_mul ?_ (norm_le_pi_norm (x - y) i) (norm_nonneg _) (pow_nonneg hB _)
      calc
        _ ≤ ∏ _a : Fin k, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hb a (i a) (g a))
        _ = B^k := by simp
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

end Q484.Stopping


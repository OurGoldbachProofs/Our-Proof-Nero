import Q484.Smooth.SimplexInverse

namespace Q484.Smooth
open MvPolynomial
variable {d J : ℕ}

theorem simplexInverse_norm (p : JetIndex d J → MvPolynomial (Fin d) ℂ)
    (i a : JetIndex d J) :
    ‖simplexInverse p i a‖ ≤
      (∑ e ∈ (p i).support, ‖(p i).coeff e‖) * ((J : ℝ) + 1) ^ J := by
  classical
  rw [simplexInverse, Matrix.of_apply, norm_mul, norm_prod]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · by_cases h : simplexExponent a ∈ (p i).support
    · exact Finset.single_le_sum (f := fun e => ‖(p i).coeff e‖)
        (fun _ _ => norm_nonneg _) h
    · have hz : (p i).coeff (simplexExponent a) = 0 := by
        simpa [MvPolynomial.mem_support_iff] using h
      rw [hz, norm_zero]
      positivity
  · calc
      _ ≤ ∏ k, ((J : ℝ) + 1) ^ a.val k := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro k _
        have hk : a.val k ≤ J + 1 :=
          (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ k)).trans (a.property.le.trans (Nat.le_succ _))
        rw [Complex.norm_natCast]
        exact_mod_cast (Nat.factorial_le_pow (a.val k)).trans
          (Nat.pow_le_pow_left hk (a.val k))
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (by simp) a.property.le

end Q484.Smooth

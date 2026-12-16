import Q484.Smooth.SimplexInterpolation
import Q484.Smooth.SimplexAffineMass
import Q484.Smooth.SimplexNorm
import Q484.Smooth.SimplexInverseNorm

namespace Q484.Smooth

noncomputable def simplexLoss (d J : ℕ) (B : ℝ) : ℝ :=
  ((J : ℝ) + d + 1 + J)^(J-1) * ((d : ℝ) * B + B + 1)^(J-1) * ((J : ℝ) + 1)^J

variable {d J N : ℕ} [NeZero N]

theorem simplexInterpolant_bound (D : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ZMod N)
    {B : ℝ} (hB : 1 ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B) (i a : JetIndex d J) :
    ‖simplexInverse (simplexInterpolant D q) i a‖ ≤ simplexLoss d J B := by
  have h0 : 0 ≤ B := zero_le_one.trans hB
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hA : ∀ j l, ‖((N : ℂ)⁻¹ • D) j l‖ ≤ B := by
    intro j l
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hN)).trans (hD j l)
  have hq : ∀ j, ‖(-((N : ℂ)⁻¹ • (fun l => ((q l).val : ℂ)))) j‖ ≤ B := by
    intro j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, norm_neg, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hj : ((q j).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (q j)).le
    have hp : (0 : ℝ) < N := zero_lt_one.trans_le hN
    exact (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hp.le)).trans
      ((inv_mul_cancel₀ hp.ne').le.trans hB)
  have h := simplexAffine_mass _ _ (simplexBasis i) h0 hA hq
  rw [Fintype.card_fin] at h
  refine (simplexInverse_norm (simplexInterpolant D q) i a).trans ?_
  unfold simplexLoss
  refine mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)
  refine mul_le_mul (simplexBasis_mass i) ?_ (by positivity) (by positivity)
  have hp : 1 ≤ (d : ℝ) * B + B + 1 := le_add_of_nonneg_left (by positivity)
  have hi := simplexBasis_degree i
  exact pow_le_pow_right₀ hp (by omega)

end Q484.Smooth

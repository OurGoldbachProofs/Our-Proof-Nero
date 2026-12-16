import Q484.Smooth.JointSampling
import Q484.Arch.Uniform

namespace Q484.Smooth
open Q484.Arch Q484.Compression

variable {R X Y : Type*} [Fintype R] [DecidableEq R] {d : ℕ}

theorem fourierTensor (L : ℕ) (c : R → (Fin d → ℤ) → ℂ)
    (Z : R → (Fin d → ℤ) → Matrix X Y ℂ) :
    jointMatrix (fun r => ∑ u ∈ retainedModes d L, c r u • Z r u) =
      ∑ a : R → ↥(retainedModes d L), (∏ r, c r (a r).val) •
        jointMatrix (fun r => Z r (a r).val) := by
  ext i j : 1
  simp only [jointMatrix, piMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h (r : R) : (∑ u ∈ retainedModes d L, c r u * Z r u (i r) (j r)) =
      ∑ u : ↥(retainedModes d L), c r u.val * Z r u.val (i r) (j r) :=
    (Finset.sum_attach (retainedModes d L) (fun u => c r u * Z r u (i r) (j r))).symm
  simp_rw [h]
  rw [Fintype.prod_sum (fun r (u : ↥(retainedModes d L)) => c r u.val * Z r u.val (i r) (j r))]
  simp only [Finset.prod_mul_distrib]

theorem fourierTensor_mass (L : ℕ) (c : R → (Fin d → ℤ) → ℂ) {B : ℝ}
    (hc : ∀ r, (∑ u ∈ retainedModes d L, ‖c r u‖) ≤ B) :
    (∑ a : R → ↥(retainedModes d L), ‖∏ r, c r (a r).val‖) ≤ B ^ Fintype.card R := by
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun r (u : ↥(retainedModes d L)) => ‖c r u.val‖)]
  have h (r : R) : (∑ u : ↥(retainedModes d L), ‖c r u.val‖) ≤ B :=
    (Finset.sum_attach (retainedModes d L) (fun u => ‖c r u‖)).trans_le (hc r)
  refine le_trans (Finset.prod_le_prod₀ (fun r _ => by positivity) (fun r _ => h r)) ?_
  simp

end Q484.Smooth

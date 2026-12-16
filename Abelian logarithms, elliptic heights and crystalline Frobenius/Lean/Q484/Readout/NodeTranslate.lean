import Q484.Main.Orbit
import Q484.Readout.TensorNorm

namespace Q484.Readout
open Filter Matrix

theorem eventually_norm_translate_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖Q484.Main.translate k τ U b z‖ ≤ (m : ℝ)^d := by
  let T := U.mulVecLin.toContinuousLinearMap
  let N : ℝ := Fintype.card (Unit ⊕ ι ⊕ (ι × ι))
  have hn : 0 ≤ N := by unfold N; positivity
  obtain ⟨n, hn'⟩ := exists_nat_gt (N * (1 + ‖τ⁻¹‖ * (‖T‖ * (‖b‖ + 1))))
  refine ⟨(D+1)*k, ?_⟩
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with m hm hm1
  intro z hz
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hD := one_le_pow₀ (n := D) h1
  have hsub : ‖b - z‖ ≤ (‖b‖ + 1) * (m : ℝ)^D := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) hD) hz
  apply (norm_tensorShear_le k (τ⁻¹ • (U *ᵥ (b - z)))).trans
  rw [← mul_pow, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  change N * (1 + ‖τ⁻¹ • T (b - z)‖) ≤ _
  rw [norm_smul]
  calc
    _ ≤ N * ((m : ℝ)^D + ‖τ⁻¹‖ * (‖T‖ * ((‖b‖ + 1) * (m : ℝ)^D))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hD
        (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))) (norm_nonneg _))) hn
    _ = N * (1 + ‖τ⁻¹‖ * (‖T‖ * (‖b‖ + 1))) * (m : ℝ)^D := by ring
    _ ≤ (m : ℝ) * (m : ℝ)^D :=
      mul_le_mul_of_nonneg_right (hn'.le.trans (by exact_mod_cast hm)) (by positivity)
    _ = _ := (pow_succ' _ _).symm

end Q484.Readout

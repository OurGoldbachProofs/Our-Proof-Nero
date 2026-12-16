import Q484.Compression.PowerError
import Q484.Smooth.PhaseAction

namespace Q484.Compression
open Q484.Smooth MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem coupling_linear_coeff (K : ℕ) (w : ℕ → ℂ) (r : σ → ℂ) (d : σ →₀ ℕ) :
    (phaseCoupling K w (phaseLinear r)).coeff d =
      if d.degree < K then w d.degree * ((phaseLinear r)^d.degree).coeff d else 0 := by
  have hh : (phaseLinear r).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (r i) i
  have hz (n : ℕ) (hne : n ≠ d.degree) :
      (C (w n) * (phaseLinear r)^n).coeff d = 0 := by
    have h : ((phaseLinear r)^n).IsHomogeneous n := by simpa using hh.pow n
    rw [coeff_C_mul, h.coeff_eq_zero (Ne.symm hne), mul_zero]
  rw [phaseCoupling, coeff_sum]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem d.degree (Finset.mem_range.mpr h)
      (fun i _ hi => hz i hi), coeff_C_mul]
  next h =>
    exact Finset.sum_eq_zero fun i hi => hz i (fun he => h (he ▸ Finset.mem_range.mp hi))

theorem coupling_error (K : ℕ) (c : ℂ) (r r' : σ → ℂ) (B R E : ℝ)
    (hc : ‖Complex.exp c‖ ≤ B) (hB : 0 ≤ B) (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hr : ∀ i, ‖r i‖ ≤ R) (hr' : ∀ i, ‖r' i‖ ≤ R) (he : ∀ i, ‖r' i - r i‖ ≤ E)
    (d : σ →₀ ℕ) :
    ‖(phaseCoupling K (fun j => Complex.exp c * expWeight j) (phaseLinear r')).coeff d -
      (phaseCoupling K (fun j => Complex.exp c * expWeight j) (phaseLinear r)).coeff d‖ ≤
      B * K * (max 1 ((Fintype.card σ : ℝ) * R))^K * E := by
  rw [coupling_linear_coeff, coupling_linear_coeff]
  split
  next h =>
    rw [← mul_sub, norm_mul, norm_mul]
    have hw : ‖expWeight d.degree‖ ≤ 1 := by
      rw [expWeight, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos d.degree)
    have hp := restricted_power_error Finset.univ r r' R E hR hE
      (fun i _ => hr i) (fun i _ => hr' i) (fun i _ => he i) d.degree d
    rw [Finset.card_univ] at hp
    rw [mul_assoc B (K : ℝ), mul_assoc B]
    refine mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hc) ?_
      (norm_nonneg _) hB
    refine hp.trans (mul_le_mul_of_nonneg_right ?_ hE)
    exact mul_le_mul (by exact_mod_cast h.le) (pow_le_pow_right₀ (le_max_left _ _) h.le)
      (by positivity) (by positivity)
  next =>
    rw [sub_self, norm_zero]
    positivity

end Q484.Compression

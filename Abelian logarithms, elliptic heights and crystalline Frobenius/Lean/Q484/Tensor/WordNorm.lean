import Q484.Criterion.OriginalCover
import Q484.Tensor.WordClear

namespace Q484.Tensor
open Q484.Readout Q484.Criterion
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

theorem wordSmallElement (cover : CenteredDiscCover F)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hne : I ≠ 0) :
    ∃ a : F, a ∈ I ∧ a ≠ 0 ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ 3 * (2 : ℝ) ^ discCost I) ∧
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ a‖) / (Module.finrank ℚ F : ℝ) ≤
        discCost I + Real.logb 2 3 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hw : (∑ _σ : F →ₐ[ℚ] ℂ, 1 / (Module.finrank ℚ F : ℝ) * discCost I) =
      discCost I := by
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    field_simp
  let r := (2 : ℝ) ^ discCost I
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a, ha, hb⟩ := cover I hne 0 (fun _ => ((2*r : ℝ) : ℂ)) (fun _ => discCost I)
    (by simp) (fun _ => rfl) hw.ge
  have hc : ‖((2*r : ℝ) : ℂ)‖ = 2*r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hn : a ≠ 0 := by
    intro h
    have hcard : 0 < Fintype.card (F →ₐ[ℚ] ℂ) := by
      rw [AlgHom.card]
      exact Module.finrank_pos
    obtain ⟨σ⟩ := Fintype.card_pos_iff.mp hcard
    have H := hb σ
    rw [h, map_zero, zero_sub, norm_neg, hc] at H
    change 2*r ≤ r at H
    linarith
  have hs (σ : F →ₐ[ℚ] ℂ) : ‖σ a‖ ≤ 3*r := by
    have h := norm_sub_norm_le (σ a) ((2*r : ℝ) : ℂ)
    rw [hc] at h
    have H : ‖σ a - ((2*r : ℝ) : ℂ)‖ ≤ r := hb σ
    linarith
  refine ⟨a, by simpa using ha, hn, hs, ?_⟩
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, Real.logb 2 (3*r) := by
      exact Finset.sum_le_sum fun σ _ =>
        Real.logb_le_logb_of_le (by norm_num) (norm_pos_iff.mpr ((map_ne_zero σ).mpr hn)) (hs σ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul,
        Real.logb_mul (by norm_num) hr.ne']
      unfold r
      unfold Real.logb
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      field_simp
      <;> ring

theorem wordSmallDenominator (cover : CenteredDiscCover F)
    (D : Ideal (𝓞 F)) (hne : D ≠ ⊥) :
    let I := (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    ∃ d : 𝓞 F, d ∈ D ∧ d ≠ 0 ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F d)‖ ≤ 3 * (2 : ℝ) ^ discCost I) ∧
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖) /
        (Module.finrank ℚ F : ℝ) ≤ discCost I + Real.logb 2 3 := by
  intro I
  obtain ⟨a, ha, hn, hs, hav⟩ := wordSmallElement cover I (FractionalIdeal.coeIdeal_ne_zero.mpr hne)
  obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mp ha
  exact ⟨d, hd, fun h => hn (by rw [h, map_zero]), hs, hav⟩

end Q484.Tensor



import Q484.Local.RegisterCost

namespace Q484.PositiveSection
open NumberField Q484.Local Q484.Smooth
open scoped NumberField

theorem letterGoodFinite {F I D S : Type} [Field F] [NumberField F]
    (raw : S → Matrix (I × D) (I × D) F) (bad : FinitePlace F → Finset I)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (aa : InfinitePlace F → ℝ)
    (hclear : ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
      ∃ E : Ideal (𝓞 F), (∀ n : ℕ, E ≤ v.maximalIdeal.asIdeal ^ n →
        J ≤ v.maximalIdeal.asIdeal ^ n) ∧ IdealClears E (raw u (i,k) (i,r))) :
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k r,
        v (raw u (i,k) (i,r)) ≤ (2 : ℝ) ^ b v) ∧
      ∀ q, coefficientCost q b aa ≤
        normalizedLogNorm J / Real.log 2 + coefficientCost ∅ (fun _ => 0) aa := by
  obtain ⟨f,hf,hv,hcost⟩ := registerFiniteCost J hJ (fun _ => 0)
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨fun v => f v / Real.log 2, fun v => div_nonneg (hf v) hp.le, ?_, ?_⟩
  · intro v u i hi k r
    obtain ⟨E,he,hz⟩ := hclear v u i hi k r
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hp.ne']
    exact hv v E he _ hz
  · intro q
    have hc := hcost q
    simp only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
      add_zero] at hc
    unfold coefficientCost
    rw [Finset.sum_empty, zero_add]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (div_le_div_of_nonneg_right hc hp.le)
    rw [Finset.sum_div]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

end Q484.PositiveSection

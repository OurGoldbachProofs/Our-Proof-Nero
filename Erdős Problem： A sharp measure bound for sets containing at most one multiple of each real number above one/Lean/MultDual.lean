import MultDefs
open MeasureTheory Set
open scoped ENNReal
namespace Multiples

variable {S holes : Set ℝ} {w : ℝ → ℝ}

theorem measurable_W (hw : Measurable w) : Measurable (W w) := by
  exact Measurable.tsum fun m : ℕ =>
    ((hw.comp (measurable_id.div_const (m:ℝ))).div_const (m:ℝ)).ennreal_ofReal

private def fiber (S : Set ℝ) (m : ℕ) : Set ℝ := {x | 0 < m ∧ (m : ℝ)*x ∈ S}

private theorem fiber_meas (hs : MeasurableSet S) (m : ℕ) : MeasurableSet (fiber S m) := by
  by_cases hm : 0 < m
  · have eq : fiber S m = (fun x : ℝ => (m:ℝ)*x) ⁻¹' S := by ext; simp [fiber,hm]
    rw [eq]
    exact hs.preimage (measurable_const_mul _)
  · simp [fiber,hm]

private theorem integral_fiber (hs : MeasurableSet S) (hw : Measurable w) (m : ℕ) :
    (∫⁻ y in S, ENNReal.ofReal (w (y / m) / m)) =
    ∫⁻ x, (fiber S m).indicator (fun z => ENNReal.ofReal (w z)) x := by
  by_cases hm : m = 0
  · subst m
    simp [fiber]
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hf : Measurable (fun y : ℝ => ENNReal.ofReal (w (y / m))) :=
    (hw.comp (measurable_id.div_const _)).ennreal_ofReal
  have hs' := hf.indicator hs
  have eq := lintegral_map (μ := volume) hs' (measurable_const_mul (m:ℝ))
  rw [Real.map_volume_mul_left hp.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hp), lintegral_indicator hs, ← lintegral_const_mul _ hf] at eq
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply lintegral_congr
    intro y
    rw [div_eq_inv_mul (w _) _, ENNReal.ofReal_mul (inv_pos.mpr hp).le]
  · apply lintegral_congr
    intro x
    have hp' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases h : (m:ℝ)*x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ fiber S m from ⟨hp',h⟩), mul_div_cancel_left₀ _ hp.ne']
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ fiber S m from fun e => h e.2)]

theorem dual (hs : MeasurableSet S) (hh : MeasurableSet holes) (ha : Admissible S)
    (hw : Measurable w) (hz : ∀ x, x ≤ 1 → w x = 0)
    (he : ∀ x ∈ holes, ∀ m : ℕ, 0 < m → (m:ℝ)*x ∉ S) :
    (∫⁻ y in S, W w y) + (∫⁻ x in holes, ENNReal.ofReal (w x)) ≤
      ∫⁻ x, ENNReal.ofReal (w x) := by
  have mf : ∀ m : ℕ, Measurable (fun y : ℝ => ENNReal.ofReal (w (y / m) / m)) :=
    fun m => ((hw.comp (measurable_id.div_const _)).div_const _).ennreal_ofReal
  have mg := fun m : ℕ => hw.ennreal_ofReal.indicator (fiber_meas hs m)
  unfold W
  rw [lintegral_tsum (fun m => (mf m).aemeasurable)]
  simp_rw [integral_fiber hs hw]
  rw [← lintegral_tsum (fun m => (mg m).aemeasurable),
    ← lintegral_indicator hh, ← lintegral_add_right _ (hw.ennreal_ofReal.indicator hh)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : 1 < x
  · by_cases h : ∃ m, x ∈ fiber S m
    · obtain ⟨m,hm⟩ := h
      have no : x ∉ holes := fun a => he x a m hm.1 hm.2
      rw [tsum_eq_single m, indicator_of_mem hm, indicator_of_notMem no, add_zero]
      intro n hn
      exact indicator_of_notMem (fun a : x ∈ fiber S n =>
        hn (ha x hx n m a.1 hm.1 a.2 hm.2)) _
    · push Not at h
      simp only [indicator_of_notMem (h _), tsum_zero, zero_add]
      exact indicator_le_self holes (fun t => ENNReal.ofReal (w t)) x
  · simp [indicator, hz x (le_of_not_gt hx)]
#print axioms dual
end Multiples

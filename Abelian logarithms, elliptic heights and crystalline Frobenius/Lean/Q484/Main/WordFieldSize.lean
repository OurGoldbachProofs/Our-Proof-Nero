import Q484.Main.WordDenominator
import Q484.Main.WordGainScale
import Q484.Local.BallPlaces
import Q484.MovingCompare.CostField

namespace Q484.Main
open Filter Q484.Scales Q484.Division Q484.MovingCompare Q484.Local
open NumberField Q484.Readout Q484.Smooth

theorem word_fixed_weight {m D : ℕ → ℕ} (h : PaperScale m D)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [pr : Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {a α : ℝ} (hlt : α < 2*a) :
    ∀ᶠ i in atTop, (D i:ℝ)^(α-2*a) ≤
      (((Ideal.span {(p : ℤ)}).ramificationIdx' place * (Ideal.span {(p : ℤ)}).inertiaDeg' place : ℕ) : ℝ) /
        (Module.finrank ℚ Base : ℝ) := by
  have hp : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [pr.out.ne_zero]
  have he : 1 ≤ (Ideal.span {(p : ℤ)}).ramificationIdx' place *
      (Ideal.span {(p : ℤ)}).inertiaDeg' place := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ place hp,
      Ideal.inertiaDeg'_eq_inertiaDeg _ place]
    exact Nat.mul_pos (place.ramificationIdx_pos ℤ) (place.inertiaDeg_pos ℤ)
  have hb : 0 < (Module.finrank ℚ Base:ℝ) := by exact_mod_cast Module.finrank_pos
  filter_upwards [h.threshold (sub_pos.mpr hlt) (Module.finrank ℚ Base:ℝ)] with i hi
  rw [← neg_sub,Real.rpow_neg (by positivity),← one_div]
  exact (div_le_div_of_nonneg_left zero_le_one hb hi).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast he) hb.le)

theorem word_field_size {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (e : ℕ) (B : ℝ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B*(m i:ℝ)^e →
      Module.finrank ℚ F ≤ m i^(e+1) ∧
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤
        (auxU k (m i):ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop B),
    h.m_top.eventually (grid_size hk (2*(e+1)))] with i hi hsize
  intro F _ _ hf
  have hb : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m i:ℝ)^(e+1) := by
    rw [pow_succ']
    exact hf.trans (mul_le_mul_of_nonneg_right hi (by positivity))
  have h₁ := (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg F)).trans hb
  have h₂ := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ F))).trans hb
  refine ⟨by exact_mod_cast h₁,?_⟩
  rw [← ballThreshold_binary]
  apply field_log_bound (mul_nonneg (Nat.cast_nonneg _) (Q484.Division.rootDiscr_nonneg F))
  have h₃ := mul_le_mul h₁ h₂ (Q484.Division.rootDiscr_nonneg F) (by positivity)
  rw [mul_comm 2, pow_mul, sq] at hsize
  exact h₃.trans (by exact_mod_cast hsize)

end Q484.Main

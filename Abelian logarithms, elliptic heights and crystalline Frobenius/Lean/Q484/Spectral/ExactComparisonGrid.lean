import Q484.Spectral.PlanarGridData
import Q484.Spectral.ImageComparison
import Q484.Spectral.PatternEntropyThree

namespace Q484.Spectral
open Real
open scoped Classical

theorem exactComparisonOfPlanarGrid {ι : Type} [Fintype ι] (Y : ι → ℝ)
    (P : (ι → ℝ) → ℝ) (diam L : ℝ)
    (hL : 0 ≤ L) (hχ : 0 ≤ diam * (log (Fintype.card ι) / log 2))
    (hP : ∀ Z, Z ≠ 0 → 0 ≤ P Z)
    (upper : P Y ≤ diam * (log (Fintype.card ι) / log 2))
    (samples : ∀ (Z G : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) →
      let α := log (1 + 3 * (frob (Y - Z - G) / frob Y)) / log 2
      let β := (b : ℝ) / (b + (q : ℝ))
      let χ := diam * (log (Fintype.card ι) / log 2)
      P Z < P Y → α + β ≤ 2/3 →
      ∀ η : ℝ, 0 < η → ∃ W : ℝ, 0 ≤ W ∧ ∀ l u : ℝ, α < l → β < u →
        l+u < 1 → Nonempty (PlanarGridData (P Y+3*W) (P Z+3*W+η)
          (P Y+χ-P Z) (L+η) l u)) :
    exactComparison Y P diam L := by
  intro Z G b q hq hz hZ hG ρ hρ
  let α := log (1 + 3 * (frob (Y - Z - G) / frob Y)) / log 2
  let β := (b : ℝ) / (b + (q : ℝ))
  let χ := diam * (log (Fintype.card ι) / log 2)
  have he : 0 ≤ frob (Y - Z - G) / frob Y :=
    div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have ha : 0 ≤ α := div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
    (log_nonneg (by norm_num))
  have hb : 0 ≤ β := by unfold β; positivity
  have hn : 0 ≤ ρ := add_nonneg ha hb
  have hlog : 0 ≤ L * (log 3 / log 2) :=
    mul_nonneg hL (div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num)))
  rcases le_or_gt (P Y) (P Z) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hρ.le) (sub_nonpos.mpr h)).trans
      (add_nonneg (mul_nonneg hn hχ) hlog)
  rcases le_or_gt ρ (2/3) with ht | ht
  · have hc := planarGridComparison (P Y) (P Z) (P Y+χ) L α β (hP _ hz)
      (h.le.trans (le_add_of_nonneg_right hχ)) hL ha hb ht (samples Z G b q hq hz hZ hG h ht)
    rw [add_sub_cancel_left] at hc
    exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (patternEntropy_le_log_three ρ ⟨hn,hρ.le⟩) hL))
  · have hgap : P Y - P Z ≤ χ := (sub_le_self _ (hP _ hz)).trans upper
    exact (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hρ.le)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 1-ρ ≤ ρ) hχ).trans
        (le_add_of_nonneg_right hlog))

end Q484.Spectral

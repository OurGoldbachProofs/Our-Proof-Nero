import Q484.PositiveSection.LetterCostBound
import Q484.PositiveSection.LetterAbsorb
namespace Q484.PositiveSection
open Q484.AddChange Q484.Scales Filter

theorem letterCostSmooth (d k w a b n m₀ u e C : ℕ) {H M₁ A F : ℝ}
    (hH : 0 ≤ H) (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m ^ e
    ∀ (M J : ℕ) (δ : ℝ), (M:ℝ) ≤ (m:ℝ)*R^C → (J:ℝ) ≤ (m:ℝ)*R^C →
    0 ≤ δ → δ ≤ F * M →
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    letterCost bits D a b J n k m₀ (Real.exp (A*M)) δ (1/R^u) M₁
      (H*(1+Real.log N)+Real.log N) (H*(1+Real.log N)) ≤ (m:ℝ) * R^(C+4) := by
  obtain ⟨B,_,hu⟩ := letterCostBound d k w a b n m₀ u hH hM hA hF
  filter_upwards [letterAbsorb B e C, eventually_gt_atTop 0,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hb hm hr
  intro R N M J δ h₁ h₂ hδ hδ' D bits
  exact (hu M J N R δ hr (pow_pos hm _) hδ hδ').trans (hb M J h₁ h₂)

end Q484.PositiveSection

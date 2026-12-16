import Q484.PositiveSection.LetterGoodArchCost
import Q484.PositiveSection.LetterCostSmooth

namespace Q484.PositiveSection
open Q484.AddChange Q484.Scales Filter

theorem letterGoodArchPowerSmooth (d k w v a b n m₀ u e C : ℕ) {H M₁ A F : ℝ}
    (hH : 0 ≤ H) (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m ^ e
    R ≤ N →
    ∀ (M J : ℕ) (δ : ℝ), (M:ℝ) ≤ (m:ℝ)*R^C → (J:ℝ) ≤ (m:ℝ)*R^C →
    0 ≤ δ → δ ≤ F * M →
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    (letterArchCost D J bits n k m₀ (Real.exp (A*M)) δ (1/R^u) M₁ +
      ((D : ℝ) + J * m₀) * (v * Real.log N)) / Real.log 2 ≤ (m:ℝ) * R^(C+5) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [letterCostSmooth d k w a b n m₀ u e C
      (add_nonneg hH (Nat.cast_nonneg v)) hM hA hF,
    smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (1 / Real.log 2))] with m hc hr ht'
  intro R N hN M J δ h₁ h₂ hδ hδ' D bits
  change 1 ≤ R at hr
  have hn : 0 ≤ Real.log N := Real.log_nonneg (hr.trans hN)
  have ha := (letterGoodArchScale v (hr.trans hN) (le_refl (N : ℝ)) hH).2.2
  have hf : 0 ≤ (H + v) * (1 + Real.log N) + Real.log N := by positivity
  apply (div_le_iff₀ ht).mpr
  refine (letterArchCost_le_letterCost bits D a b J n k m₀ _ _ _ _ _ _ _ hf ha).trans ?_
  refine (hc M J δ h₁ h₂ hδ hδ').trans ?_
  have hrt : 1 ≤ R * Real.log 2 := (div_le_iff₀ ht).mp ht'
  change (m : ℝ) * R ^ (C + 4) ≤ (m : ℝ) * R ^ (C + 4 + 1) * Real.log 2
  rw [pow_succ R (C + 4), ← mul_assoc, mul_assoc _ R]
  exact le_mul_of_one_le_right (by positivity) hrt

end Q484.PositiveSection


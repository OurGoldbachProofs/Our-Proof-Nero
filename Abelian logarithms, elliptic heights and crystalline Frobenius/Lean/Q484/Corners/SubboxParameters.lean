import Q484.Corners.SubboxScale
import Q484.Corners.SubboxBudget

namespace Q484.Corners
open Filter Q484.Scales

theorem subbox_parameters {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C z c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      0 < side ∧ side ≤ (m i)^k ∧ (side:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^C ∧
      ∀ {n : ℕ} (f : Fin n → ℤ), (n:ℝ) ≤ R^z →
        (∀ j, ((f j).natAbs:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^a*R^c) →
        2 * ⌈R⌉₊^3 * (5 * ∑ j, (f j).natAbs) ≤ side := by
  filter_upwards [subbox_scale_of_pos h hk ha C, subbox_budget h ha C z c] with i hs hb
  intro R side
  have hr : 0 < R := smoothR_pos _
  exact ⟨hs.1, hs.2, Nat.floor_le (by positivity), fun f hn hf => hb f hn hf⟩

end Q484.Corners

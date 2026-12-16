import Q484.Scales.CoordinateWave

namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Smooth

theorem orbit_wave_scale {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let x := gridY (m i)
      let u := auxU k (m i)
      0 ≤ x ∧ (u:ℝ)^1203 ≤ x^3 ∧ (waveIndices x).card ≤ 2^u := by
  have hk' : 0 < k := by omega
  filter_upwards [h.grid_scales hk', h.m_top.eventually (eventually_grid_wave_card hk')]
    with i hs hw
  obtain ⟨_, hx, _, _, _, _, hu⟩ := hs
  exact ⟨hx, hu, hw.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ 4))⟩

end Q484.MovingCompare

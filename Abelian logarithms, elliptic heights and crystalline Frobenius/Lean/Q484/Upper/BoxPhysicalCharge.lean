import Q484.Scales.CoordinateGrid
namespace Q484.Upper
open Filter Q484.Scales Q484.Smooth

theorem boxPhysicalCharge {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let n := k*(3*2^k)
      n ≤ U ∧ (((waveIndices (gridY (m i))).card*n*(8*U^500):ℕ):ℝ) ≤ smoothR (m i)^3 := by
  filter_upwards [h.coordinate_grid hk (by decide : 0 < 1), h.coordinate_charge_scale k,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hc hu hr
  intro U n
  have hn : n ≤ U := hc.2.2.2.2.1
  have hs : 1 ≤ smoothR (m i) := hr
  refine ⟨hn, ?_⟩
  have hn' : (n : ℝ) ≤ U := by exact_mod_cast hn
  have hw := coordinate_grid_wave_card _ hs
  have hp := zero_le_one.trans hs
  push_cast
  calc
    _ ≤ 2*smoothR (m i)*U*(8*(U:ℝ)^500) := by gcongr
    _ = smoothR (m i)*(16*(U:ℝ)^501) := by rw [pow_succ (U:ℝ) 500]; ring
    _ ≤ smoothR (m i)*smoothR (m i) := mul_le_mul_of_nonneg_left hu hp
    _ ≤ smoothR (m i)^3 := by rw [← sq]; exact pow_le_pow_right₀ hs (by decide)
end Q484.Upper

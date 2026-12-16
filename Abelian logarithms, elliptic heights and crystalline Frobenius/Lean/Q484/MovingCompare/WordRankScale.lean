import Q484.Scales.CoordinateActualRank
import Q484.Scales.CoordinateWave
import Q484.Scales.RankAbsorb

namespace Q484.MovingCompare
open Filter Q484.Smooth Q484.Scales
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem eventual_word_rank {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (A c : ℝ) :
    ∀ᶠ i in atTop,
      let u := auxU k (m i)
      let x := gridY (m i)
      ∀ a q : ℕ, (q:ℝ) * smoothR (m i)^30 ≤ a * A * (u:ℝ)^c →
        (waveIndices x).card * q ≤ a / (4*u^500) := by
  filter_upwards [h.grid_original k, h.rank_absorb hk A c,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1)] with i hg hr hs hu
  intro u x a q hq
  have hup : 0 < u := hu
  have hR := smoothR_pos (m i)
  have h1 := hr q a (by positivity) (by positivity) hq
  have h2 := coordinate_grid_wave_card (m i) hs
  have h3 : ((waveIndices x).card:ℝ) * q * (4*(u:ℝ)^500) ≤ a := by
    calc
      _ ≤ 2*smoothR (m i) * q * (4*(u:ℝ)^500) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = 4*smoothR (m i)*(2*(u:ℝ)^500)*q := by ring
      _ ≤ 4*smoothR (m i)*gridZ (m i)*q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 (by positivity)) (by positivity)
      _ ≤ _ := h1
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*u^500)).mpr
  exact_mod_cast h3

theorem rank_to_nat {u r a : ℕ} (hu : 0 < u)
    (h : (r:ℝ) ≤ a/(2*(u:ℝ)^500)) : r ≤ a/(2*u^500) := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*u^500)).mpr
  exact_mod_cast (le_div_iff₀ (by positivity : 0 < 2*(u:ℝ)^500)).mp h

end Q484.MovingCompare


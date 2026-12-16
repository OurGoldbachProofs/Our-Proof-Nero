import Q484.Quant.StationWaveCost
import Q484.Quant.StationWaveIncrement

namespace Q484.Quant
open Q484.Local Q484.Tensor Q484.Smooth NumberField

theorem station_wave_budget {F I : Type} [Field F] [NumberField F] [Fintype I]
    {p block rawBits waveRows r U M T bits length : ℕ} {L H P A Hbudget y R c extra : ℝ}
    (hp : 1 < p) (hL : 1 ≤ L) (hb : (rawBits : ℝ) ≤ L) (hh : Hbudget ≤ L)
    (hf : Real.log ((block.factorial : ℝ)^waveRows) ≤ L) (ha : A ≤ L)
    (hH : H ≤ L) (ht : ballThreshold F ≤ L) (hi : Real.log (Fintype.card I : ℝ) ≤ L)
    (hP : P ≤ L) (hr : r ≤ 2^U) (hbits : 2*U+2*M+T+1+2 ≤ bits)
    (hw : Real.log (((waveIndices y).card : ℝ)+1) ≤ L) (hl : (bits : ℝ) ≤ L)
    (hx : extra ≤ L) (hlen : (length : ℝ) ≤ R) (hR : 106 + 8 * Real.log p ≤ R)
    (hscale : L ≤ P * R^c) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let cost := (rawBits + Hbudget + Real.log ((block.factorial : ℝ)^waveRows) / Real.log 2 + A) * Real.log 2 +
      (2 * (e : ℝ) * Real.log p + Real.log (max 1
        ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ)^m / (p : ℝ)^e)^2))) +
      Real.log 2
    (cost + (Real.log (((2 : ℕ)^bits)^2 : ℕ) +
      Real.log (max 1 (max (1 + 2 / (2 : ℝ)^bits)
        (max ((r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
          (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) (2^M + 2 / (2 : ℝ)^bits))))) +
      Real.log (((waveIndices y).card : ℝ)+1) + extra) * length ≤ P * R^(c+2) := by
  intro e m cost
  have hc : cost ≤ (100 + 8 * Real.log p) * L :=
    station_wave_cost (F := F) (I := I) hp hL hb hh hf ha hH ht hi hP
  have hw' := station_wave_increment hr hbits hw hl
  have hp' : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  have hR' : 0 < R := by linarith only [hp', hR]
  have hL' : 0 ≤ L := zero_le_one.trans hL
  rw [Real.rpow_add hR', Real.rpow_two]
  refine le_trans (b := (106 + 8 * Real.log p) * L * length) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg length)
    linarith only [hc, hw', hx]
  calc
    _ ≤ R * L * R := mul_le_mul (mul_le_mul_of_nonneg_right hR hL') hlen
      (Nat.cast_nonneg _) (mul_nonneg hR'.le hL')
    _ ≤ R * (P * R^c) * R := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale hR'.le) hR'.le
    _ = _ := by ring

end Q484.Quant

import Q484.Tensor.PackedAxis
import Q484.Tensor.PackedGap
import Q484.Tensor.PackedRank
import Q484.Tensor.PackedVolume

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Real
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem physical_packing (Copies Rep Core : Type) [Fintype Copies] [Fintype Rep] [Fintype Core]
    (steps d U : ℕ)
    (ha : 0 < Fintype.card Copies) (hi : 0 < Fintype.card Rep) (hh : 0 < Fintype.card Core)
    (hd : 0 < d) (hu : 2 ≤ U) (hs : steps + 1 ≤ U)
    (hc : Fintype.card Copies * Fintype.card Rep ≤ 2^U)
    (vol : (Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core ≤
      2^steps*d*(1+1/(U:ℝ)^200))
    (gain : 7 * log 2 + 600 * log U ≤
      (steps:ℝ)*log 2 - log (Fintype.card Copies) - 2*log (Fintype.card Core)) :
    let repeatFactor := packingRepeat (Fintype.card Copies) U
    let rankWidth := ⌊(Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊
    let stationC := logb 2 ((repeatFactor:ℝ)*Fintype.card Rep)
    let stationH := logb 2 ((packingBound (Fintype.card Copies) repeatFactor steps:ℝ)*Fintype.card Core)
    let saving := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    0 ≤ stationC ∧ 0 ≤ stationH ∧ stationC ≤ (U:ℝ) ∧
    saving = (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2 ∧
    stationC + stationH ≤ (steps:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (steps:ℝ) - 2*stationH ∧ 0 < repeatFactor ∧
    ⌊(Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ rankWidth ∧
    (Fintype.card (Fin repeatFactor × Rep):ℝ) ≤ exp (stationC * log 2) ∧
    (Fintype.card (Fin (packingBound (Fintype.card Copies) repeatFactor steps) × Core):ℝ) ≤
      exp (stationH * log 2) ∧
    (rankWidth:ℝ) ≤ (Fintype.card (Fin repeatFactor × Rep):ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card Copies) repeatFactor steps) × Core) *
        ((U:ℝ)^500)⁻¹ := by
  intro r w c h saving
  have hr := packingRepeat_pos (Fintype.card Copies) U
  have hb := packingHeight_pos (U := U) steps ha
  have h₁ := packed_axis (Nat.mul_pos hr hi)
  have h₂ := packed_axis (Nat.mul_pos hb hh)
  simp only [Nat.cast_mul] at h₁ h₂
  refine ⟨h₁.1,h₂.1,packed_repeat_cost ha hi hc,rfl,?_,
    packedGap _ _ U steps ha hh (by omega) (by omega) gain,hr,le_rfl,?_,?_,?_⟩
  · simpa only [c,h,r,packingRepeat,logb,one_div] using packedVolume _ _ _ steps d U ha hi hh hd hu hs vol
  · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using h₁.2
  · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using h₂.2
  · exact packedRank Rep Core hr (Nat.cast_nonneg U) (Nat.floor_le (by positivity))

end Q484.Criterion

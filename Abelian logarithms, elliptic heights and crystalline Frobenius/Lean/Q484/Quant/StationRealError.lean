import Q484.Quant.LocalStationRead
import Q484.Criterion.StreamReal

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem station_real_error {F : Type} [Field F] [NumberField F]
    {H m N s : ℕ} (copies : ℕ)
    (endpoint : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F)
    (σ₀ : F →ₐ[ℚ] ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (err : ∀ u v, ‖stationIdentity u v - σ₀ (stationMatrix endpoint u v)‖ ≤ ε) :
    ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) copies ∘
        streamEntries (m*s) (Fintype.card (sliceData H m N s)) copies) -
      traceVector (fun j => (σ₀ (stationTensor copies endpoint j)).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) copies)) *
        (copies * ε * (1 + ε) ^ copies) := by
  let B := 1 + ∑ σ : F →ₐ[ℚ] ℂ, ∑ u, ∑ v, ‖σ (stationMatrix endpoint u v)‖
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine (stream_real_bounds copies (stationMatrix endpoint) σ₀ hb he ?_ err).1
  intro σ u v
  calc
    _ ≤ ∑ j, ‖σ (stationMatrix endpoint u j)‖ :=
      Finset.single_le_sum (f := fun j => ‖σ (stationMatrix endpoint u j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
    _ ≤ ∑ i, ∑ j, ‖σ (stationMatrix endpoint i j)‖ :=
      Finset.single_le_sum (f := fun i => ∑ j, ‖σ (stationMatrix endpoint i j)‖)
        (fun _ _ => by positivity) (Finset.mem_univ u)
    _ ≤ ∑ τ : F →ₐ[ℚ] ℂ, ∑ i, ∑ j, ‖τ (stationMatrix endpoint i j)‖ :=
      Finset.single_le_sum (f := fun τ : F →ₐ[ℚ] ℂ => ∑ i, ∑ j, ‖τ (stationMatrix endpoint i j)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)
    _ ≤ B := le_add_of_nonneg_left zero_le_one

end Q484.Quant

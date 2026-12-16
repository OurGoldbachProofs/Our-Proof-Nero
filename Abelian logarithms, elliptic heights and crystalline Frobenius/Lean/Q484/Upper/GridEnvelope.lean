import Q484.Upper.GridAmplitude
import Q484.Upper.NodeEnvelope

namespace Q484.Upper
open Q484.Smooth Q484.Spectral Real

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem grid_envelope {K I : Type} [Field K] [NumberField K] [Fintype I]
    {H m N s d U M T bits r : ℕ} {x B W : ℝ}
    (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2))
    (τ : K →ₐ[ℚ] ℂ) (base : Entry (m*s) d → K)
    (he : arrayNorm ((fun j => τ (base j)) - identityEntry (m*s) d) ≤
      1 / (2 : ℝ)^(U^400) * arrayNorm (identityEntry (m*s) d))
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hB : 0 ≤ B) (hs : ((waveIndices x).card : ℝ) * B ≤ 2^T)
    (hW : ((U + U*(m*s+1) + (M+1)*2 + (3*U+2*M+T+4)*(m*s) + 1 : ℕ) : ℝ) ≤ W)
    (hall : ∀ (σ : K →+* ℂ) j, ‖σ (base j)‖ ≤
      (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s)) :
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ (2 : ℝ)^W) ∧
    arrayNorm (fun j => τ (base j)) ≤ (2 : ℝ)^((U:ℝ)+1) ∧
    arrayNorm (identityEntry (m*s) d) ≤ (2 : ℝ)^((U:ℝ)+1) ∧
    arrayNorm ((fun j => τ (base j)) - identityEntry (m*s) d) ≤
      (2 : ℝ)^((U:ℝ) - (U:ℝ)^400) := by
  obtain ⟨hsq,hrest⟩ := grid_amplitude w e hc _ he
  exact ⟨nodeEnvelope_real base hW (nodeEnvelope (m:=m) (s:=s) (M:=M)
    base hb hr hd hB hs hsq le_rfl hall),hrest⟩

end Q484.Upper

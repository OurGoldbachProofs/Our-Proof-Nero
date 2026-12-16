import Q484.Quant.StationWaveInputs
import Q484.Quant.StationWaveBudget
import Q484.Quant.StationWaveEnvelope
import Q484.Quant.LocalStationsEnvelope

namespace Q484.Quant
open Q484.Mixed Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 1300000 in
theorem station_wave_prepared {Row Drow J V : Type} [Fintype Row] [Fintype Drow] {rows window : ℕ}
    (places : Finset (Ideal (𝓞 F))) (y : ℝ) (bits : ℕ)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix (Row × Drow) (Row × Drow) F)
    (out : Matrix J (Row × Drow) F) (input : Matrix (Row × Drow) J F)
    (hindex : ∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    {r U M T : ℕ}
    (hw' : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hoff' : ∀ t (τ : F →+* ℂ) i j, ‖τ (offset t i j)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (hout' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hi' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    {p block rawBits waveRows d : ℕ} {waveH P waveA Hbudget : ℝ}
    {L R c extra : ℝ}
    (hprime : 1 < p) (hL : 1 ≤ L) (hb : (rawBits : ℝ) ≤ L) (hh : Hbudget ≤ L)
    (hf : Real.log ((block.factorial : ℝ)^waveRows) ≤ L) (ha : waveA ≤ L)
    (hH : waveH ≤ L) (ht : ballThreshold F ≤ L) (hI : Real.log (Fintype.card (Row × Drow) : ℝ) ≤ L)
    (hP : P ≤ L) (hr : r ≤ 2^U) (hbits : 2*U+2*M+T+1+2 ≤ bits)
    (hwave : Real.log (((waveIndices y).card : ℝ)+1) ≤ L) (hl : (bits : ℝ) ≤ L)
    (hx : extra ≤ L) (hlen : ((rows*window+2 : ℕ) : ℝ) ≤ R)
    (hR : 106 + 8 * Real.log p ≤ R) (hscale : L ≤ P * R^c)
    (packets : waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (MvPolynomial V F))
    (hp : ∀ u i j, (packets u i j).totalDegree ≤ d)
    (perm : Ideal (𝓞 F) → Equiv.Perm (Row × Drow))
    (correction : Matrix (Row × Drow) (Row × Drow) F)
    (lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) F) :
    let shift := fun v t z => waveShear (perm v) (letterRaw packets t z)
    let op := fun v t z => shift v t z * (waveShear (perm v) correction).map C + (lift v t z).map C
    WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH P block rawBits waveRows waveA Hbudget op →
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (index t k)) + (offset t).map C
    ∃ coef : ℝ, (coef + extra) * ((rows*window+2 : ℕ) : ℝ) ≤ P * R^(c+2) ∧
    (∀ v ∈ places, ∀ t i j, (poly v t i j).totalDegree ≤ d) ∧
    ∀ v ∈ places, jointEnvelope (K := F) (fun x =>
      (∃ z i j r, (poly v z i j).coeff r = x) ∨
      (∃ i j r, (C (out i j) : MvPolynomial V F).coeff r = x) ∨
      (∃ i j r, (C (input i j) : MvPolynomial V F).coeff r = x))
      coef := by
  intro shift op hop poly
  have hdata := station_wave_inputs (rows := rows) (window := window)
    (p := p) (block := block) (rawBits := rawBits) (waveRows := waveRows) (waveH := waveH)
    (P := P) (waveA := waveA) (Hbudget := Hbudget) places y bits index w offset out input
    hindex hw hoff hout hi hw' hoff' hout' hi' packets hp perm correction lift hop
  exact ⟨_, station_wave_budget (F := F) (I := Row × Drow) hprime hL hb hh hf ha hH ht hI
    hP hr hbits hwave hl hx hlen hR hscale, hdata⟩

end Q484.Quant

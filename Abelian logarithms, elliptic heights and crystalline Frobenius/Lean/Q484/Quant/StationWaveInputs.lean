import Q484.Quant.StationWaveDegree
import Q484.Quant.StationWaveEnvelope
import Q484.Quant.LocalStationsEnvelope

namespace Q484.Quant
open Q484.Mixed Q484.Local Q484.Tensor Q484.Smooth NumberField MvPolynomial
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 1300000 in
theorem station_wave_inputs {Row Drow J V : Type} [Fintype Row] [Fintype Drow] {rows window : ℕ}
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
    {A B D : ℝ}
    (hw' : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ A)
    (hoff' : ∀ t (τ : F →+* ℂ) i j, ‖τ (offset t i j)‖ ≤ B)
    (hout' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (out i j)‖ ≤ D)
    (hi' : ∀ τ : F →+* ℂ, ∀ i j, ‖τ (input i j)‖ ≤ D)
    {p block rawBits waveRows d : ℕ} {waveH P waveA Hbudget : ℝ}
    (packets : waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (MvPolynomial V F))
    (hp : ∀ u i j, (packets u i j).totalDegree ≤ d)
    (perm : Ideal (𝓞 F) → Equiv.Perm (Row × Drow))
    (correction : Matrix (Row × Drow) (Row × Drow) F)
    (lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) F) :
    let shift := fun v t z => waveShear (perm v) (letterRaw packets t z)
    let op := fun v t z => shift v t z * (waveShear (perm v) correction).map C + (lift v t z).map C
    WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH P block rawBits waveRows waveA Hbudget op →
    let L := Real.log p / Real.log 2
    let e := ⌈waveH / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    let H := ((rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ waveRows) / Real.log 2 + waveA) * Real.log 2 +
      (2 * (e : ℝ) * Real.log p + Real.log (max 1
        ((Fintype.card (Row × Drow) : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
      Real.log 2)
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (index t k)) + (offset t).map C
    (∀ v ∈ places, ∀ t i j, (poly v t i j).totalDegree ≤ d) ∧
    ∀ v ∈ places, jointEnvelope (K := F) (fun x =>
      (∃ z i j r, (poly v z i j).coeff r = x) ∨
      (∃ i j r, (C (out i j) : MvPolynomial V F).coeff r = x) ∨
      (∃ i j r, (C (input i j) : MvPolynomial V F).coeff r = x))
      (H + (Real.log (((2 : ℕ)^bits)^2 : ℕ) + Real.log (max 1 (max A (max B D)))) +
        Real.log (((waveIndices y).card : ℝ)+1)) := by
  intro shift op hop L e m H poly
  refine ⟨fun v _ => station_wave_degree packets hp perm correction lift index w offset v, ?_⟩
  exact station_wave_envelope (rows := rows) (window := window) (H := H)
    places y bits index w offset out input op hindex hw hoff hout hi hw' hoff' hout' hi' hop

end Q484.Quant

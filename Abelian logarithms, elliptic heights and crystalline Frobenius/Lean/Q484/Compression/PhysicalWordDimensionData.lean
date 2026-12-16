import Q484.Compression.PhysicalUniform
import Q484.Smooth.WaveTransfer



namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Real Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

set_option exponentiation.threshold 1100

def PhysicalWordSizes (r : ℕ) (I Core : Type) [Fintype I] [Fintype Core]
    (total N s U : ℕ) (y : ℝ) : Prop :=
  let H := Fintype.card Core
  let V := U*((waveIndices y).card+1)
  let D := Fintype.card (sliceData H total N s)
  let a := uniformActive (N^total) r V
  let steps := total*s
  Nonempty (sliceData H total N s) ∧ 40 ≤ U ∧ 0 < steps ∧ H*N^total ≤ 2^(U/2) ∧
  steps+1 ≤ U ∧ Fintype.card I ≤ 2^U ∧ (waveIndices y).card ≤ 2^U ∧
  ∃ (rankWidth repeatFactor : ℕ) (stationC stationH : ℝ),
    Fintype.card Core ≤ 2^(2*U) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Core)) +
      Fintype.card (Fin rankWidth) ≤ 2^(2*U) ∧
    0 < repeatFactor ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ rankWidth ∧
    0 ≤ stationC ∧ 0 ≤ stationH ∧ stationC ≤ (U:ℝ) ∧
    stationC + stationH ≤ (steps:ℝ) + log D / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (steps:ℝ) - 2*stationH ∧
    (Fintype.card (Fin repeatFactor × Fin r):ℝ) ≤ exp (stationC * log 2) ∧
    (Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core):ℝ) ≤
      exp (stationH * log 2) ∧
    (rankWidth:ℝ) ≤ (Fintype.card (Fin repeatFactor × Fin r):ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core) *
        ((U:ℝ)^500)⁻¹

def PhysicalWordDimensions (I Core : Type) [Fintype I] [Fintype Core]
    (total N s U : ℕ) (y : ℝ) : Prop :=
  let H := Fintype.card Core
  let D := Fintype.card (sliceData H total N s)
  let T := log D + log H + 1 + 7*log 2 + 600*log U
  PhysicalWordSizes ⌈exp T⌉₊ I Core total N s U y

end Q484.Criterion



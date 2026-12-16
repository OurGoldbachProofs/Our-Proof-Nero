import Q484.MovingCompare.Build

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Finset Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

structure Realization (event : (K ≃ₐ[F] K) → Prop)
    (u : ℕ) (W P : ℝ) where
  τ : K →ₐ[ℚ] ℂ
  i : F
  hi : τ (algebraMap F K i) = Complex.I
  s : ℕ
  d : ℕ
  base : Entry s d → K
  grid : GridInput τ base u W
  model : (K ≃ₐ[F] K) → Entry s d → ℂ
  chain : ∀ g : K ≃ₐ[F] K, g ≠ 1 → event g → Nonempty (ChainData τ g base (model g) P)
  t : ℕ
  ht : (t : ℝ) = (u : ℝ)^100
  N : ℕ
  hN : (N : ℝ) ≤ (u : ℝ)^2
  hK : Module.finrank ℚ K ≤ 2^N
  hfield : logb 2 (Module.finrank ℚ K : ℝ) ≤ W
  hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W
  cover : DiscCover K
  L : ℕ
  hL : L ≤ 2^N
  wt : K → (↥(badSet event) × Bool) → GaussianInt[X]
  wave : Wave s d t L wt
  plane : Plane wave u
  b : ℕ
  hb : 0 < (b : ℝ)
  hw : (b : ℝ) ≤ W
  roundErr : ℝ
  hround : roundErr ≤ (2 : ℝ)^(-((u : ℝ)^380))
  rounding : ∀ ξ, (∀ g ∈ badSet event, ‖orbitEmbedding τ g ξ‖ ≤ (2 : ℝ)^(P/3)) →
    Nonempty (VarFactors (signedArrays model (badSet event))
      (signedWeights (orbitEmbedding (F := F) τ) (badSet event) ξ)
      t (fun j => ∑ v, wave.poly ξ v j) L b (P / 3) roundErr)

end
end Q484.MovingCompare


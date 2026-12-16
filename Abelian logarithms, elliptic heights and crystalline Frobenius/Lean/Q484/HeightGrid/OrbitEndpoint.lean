import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.WholeGrid

namespace Q484.HeightGrid
open Q484.MovingCompare Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant
open Q484.Readout Q484.Smooth Q484.Compression NumberField
open scoped NumberField Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)] {event : (K ≃ₐ[F] K) → Prop}
    {u m degree : ℕ} {W R precision : ℝ}

/-- Keep the same algebraic input and output matrices when passing to
the ordered marked words. The clearing ideal belongs to that matrix. -/
theorem arithmetic_endpoint (v : ArithmeticInput event u m degree W precision) :
    ∃ j : Fin (v.n*v.l) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices v.x → |j t k| ≤ (2 : ℤ)^(waveBit t) * ⌊v.x^3/2⌋₊) ∧
    ∃ c : Fin (v.n*v.l) × Bool → ℕ → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^v.bits) : 𝓞 K)}) (c t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (c t k)‖ ≤ 1 + 2 / (2 : ℝ)^v.bits) ∧
    ∃ corr : Fin (v.n*v.l) × Bool → Matrix v.X v.X K,
    ∃ out : Matrix (sliceEndpoint v.H v.n v.N₀ v.l) v.X K,
    ∃ input : Matrix v.X (sliceEndpoint v.H v.n v.N₀ v.l) K,
      (∀ t (τ : K →+* ℂ), ((corr t).map τ).rank ≤ v.r) ∧
      (∀ t i k, IdealClears ((Ideal.span {(↑((2 : ℕ)^v.bits) : 𝓞 K)})^2) (corr t i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^v.bits) : 𝓞 K)}) (out i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^v.bits) : 𝓞 K)}) (input i k)) ∧
      (∀ t (τ : K →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (v.r : ℝ) * (1 + 2 / (2 : ℝ)^v.bits) *
        (2^(2*u+2*v.M+v.T+1) + 2 / (2 : ℝ)^v.bits)) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^v.M + 2 / (2 : ℝ)^v.bits) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^v.M + 2 / (2 : ℝ)^v.bits) ∧
      Nonempty (GridInput v.τ
        (sliceK ((fun t => ∑ k ∈ waveIndices v.x, c t k • v.Z t (j t k)) + corr)
          word out input ∘ gridIndex (reverseBitsEquiv (v.n*v.l)) v.dataEquiv) u W) := by
  obtain ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',terms,eq,_,_,_,_,grid⟩ :=
    wholeFull_grid v.τ (algebraMap F K v.ii) v.hii v.bits v.e v.f v.A v.D v.hda v.hA v.hD
      v.x v.E v.Z v.hE v.he v.hM v.hsmall v.hsize v.hshift v.hrd v.hbits v.hd v.hn v.hu
      v.hm v.hP v.hx v.hx' (reverseBitsEquiv (v.n*v.l)) v.dataEquiv v.J v.hJ v.hden v.hB v.hall
      v.hδ v.hdl v.hnl v.hJlog v.hW
  refine ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',?_⟩
  rw [eq]
  exact grid

end Q484.HeightGrid

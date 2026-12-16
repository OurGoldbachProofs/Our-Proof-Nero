import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.WholeGrid

namespace Q484.HeightGrid
open Real Q484.MovingCompare Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant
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
theorem orbit_endpoint (p : OrbitStream event u m degree W R precision) :
    let T := ⌈W⌉₊+u+1
    let bits := p.P+u+(2*u+2*p.M+T+1)+4
    ∃ j : Fin (p.n*p.l) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices p.x → |j t k| ≤ (2 : ℤ)^(waveBit t) * ⌊p.x^3/2⌋₊) ∧
    ∃ c : Fin (p.n*p.l) × Bool → ℕ → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (c t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (c t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ corr : Fin (p.n*p.l) × Bool → Matrix p.X p.X K,
    ∃ out : Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K,
    ∃ input : Matrix p.X (sliceEndpoint p.H p.n p.N₀ p.l) K,
      (∀ t (τ : K →+* ℂ), ((corr t).map τ).rank ≤ p.r) ∧
      (∀ t i k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (corr t i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input i k)) ∧
      (∀ t (τ : K →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (p.r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*p.M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^p.M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^p.M + 2 / (2 : ℝ)^bits) ∧
      Nonempty (GridInput p.τ
        (sliceK ((fun t => ∑ k ∈ waveIndices p.x, c t k • ((p.digits t (j t k)).map p.Z).prod) + corr)
          word out input ∘ gridIndex (reverseBitsEquiv (p.n*p.l)) p.dataEquiv) u (W*R)) := by
  have hu : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by have := p.hu; omega)
  have hW := p.hW
  have hR := p.hR
  have hW' : 1 ≤ W := by linarith
  have hR' : 32 ≤ R := by linarith
  have hp : 0 ≤ precision := (show 0 ≤ 200*(u:ℝ)*(W*R) by positivity).trans p.hprec
  have hd : 0 < p.d := by
    let a := p.dataEquiv.symm (Classical.choice (inferInstance : Nonempty (sliceData p.H p.n p.N₀ p.l)))
    exact lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  obtain ⟨hn,hdl,hnl⟩ := slice_bits p.e p.f p.A p.D p.hda p.dataEquiv hd
    (by have := p.hu; omega : 2 ≤ u) p.hd
  intro T bits
  obtain ⟨ht,hsize,hsmall,hw,hcost,hk,hk₀,hk'⟩ :=
    orbit_choices hu hW hR hn p.hMW p.hPW (hp.trans p.hle) p.hwave p.hδ p.hε
  obtain ⟨J,hJ,hden,hall,hJlog⟩ := (p.sizes.enlarge hw).bounds
  obtain ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',terms,eq,_,_,_,_,grid⟩ :=
    wholeFull_grid p.τ (algebraMap F K p.ii) p.hii bits p.e p.f p.A p.D p.hda p.hA p.hD
      p.x p.E (fun t z => ((p.digits t z).map p.Z).prod) p.hE p.he p.hM hsmall hsize
      p.hshift p.hrd le_rfl p.hd hn p.hu p.hm p.hP p.hx p.hx' (reverseBitsEquiv (p.n*p.l))
      p.dataEquiv J hJ hden (by positivity) hall p.hδ hdl hnl hJlog hcost
  refine ⟨j,hj,c,hc,hc',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',?_⟩
  rw [eq]
  exact grid

end Q484.HeightGrid

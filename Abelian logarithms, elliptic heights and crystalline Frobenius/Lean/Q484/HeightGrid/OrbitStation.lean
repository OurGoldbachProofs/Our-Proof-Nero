import Q484.HeightGrid.OrbitDirect
import Q484.HeightGrid.StationGridMultiplier
import Q484.HeightGrid.StationTarget

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Filter Q484.Scales Q484.Smooth Q484.Quant
open Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Tensor Q484.MovingCompare
open scoped Classical

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096


set_option synthInstance.maxSize 4096
open Q484.Upper Q484.Compression Q484.Spectral

theorem eventual_orbit_station {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ) {α a : ℝ} (hα : 0 < α) (ha : α < a)
    (k e : ℕ) (B c : ℝ) :
    ∀ᶠ idx in atTop,
      let q := upperQ α (μ idx) (Δ idx)
      ∃ n : ℕ, ∀ {F : Type} [Field F] [NumberField F] [Algebra Base F]
        [IsScalarTower ℚ Base F] [FiniteDimensional Base F] [IsGalois Base F]
        [Fintype (F ≃ₐ[Base] F)] {event : (F ≃ₐ[Base] F) → Prop}
        {u m degree : ℕ} {W R prec : ℝ} (v : OrbitStream event u m degree W R prec),
      complexBallApproximation F →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * (μ idx : ℝ)^e →
      ∀ (height : ℝ), precision ((a+α)/2) (μ idx) (Δ idx) / 3 ≤ height →
      ∀ (t : ℕ), (t : ℝ) ≤ (auxU k (μ idx) : ℝ)^100 →
      u ≤ auxU k (μ idx) → W*R ≤ (μ idx : ℝ) * smoothR (μ idx)^c →
    let T := ⌈W⌉₊+u+1
    let bits := v.P+u+(2*u+2*v.M+T+1)+4
    ∃ j : Fin (v.n*v.l) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices v.x → |j t k| ≤ (2 : ℤ)^(waveBit t) * ⌊v.x^3/2⌋₊) ∧
    ∃ c : Fin (v.n*v.l) × Bool → ℕ → F,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (c t k)) ∧
      (∀ t k (τ : F →+* ℂ), ‖τ (c t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ corr : Fin (v.n*v.l) × Bool → Matrix v.X v.X F,
    ∃ out : Matrix (sliceEndpoint v.H v.n v.N₀ v.l) v.X F,
    ∃ input : Matrix v.X (sliceEndpoint v.H v.n v.N₀ v.l) F,
      (∀ t (τ : F →+* ℂ), ((corr t).map τ).rank ≤ v.r) ∧
      (∀ t i k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i k)) ∧
      (∀ i k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i k)) ∧
      (∀ t (τ : F →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (v.r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*v.M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : F →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^v.M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : F →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^v.M + 2 / (2 : ℝ)^bits) ∧
      let ops := (fun t => ∑ k ∈ waveIndices v.x, c t k • ((v.digits t (j t k)).map v.Z).prod) + corr
      ∃ G : GridInput v.τ (sliceK ops word out input ∘ gridIndex (reverseBitsEquiv (v.n*v.l)) v.dataEquiv) u (W*R),
      let D := G.G
      let A := sliceMatrix ops word out input
      ∃ d : 𝓞 F, d ∈ D ∧ d ≠ 0 ∧
      let z := algebraMap (𝓞 F) F d
      let mult := z ^ t
      let den := fun _ : ↥(primesOverFinset place (𝓞 F)) => (p : 𝓞 F)^n
      let exp := fun v : Ideal (𝓞 F) => place.ramificationIdx' v * n
      (∀ v, den v ∈ v.val ^ exp v.val) ∧
      (∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
        (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height) ∧
      mult ≠ 0 ∧
      discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) exp) +
        (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ) ∧
      (∀ m : Ideal (𝓞 F), ∀ i j, (z • A) i j ∈ Q484.Upper.nodeRing F m) ∧
      (∀ (i : Fin t → sliceWords v.n v.l × sliceEndpoint v.H v.n v.N₀ v.l) (j : Fin t → sliceEndpoint v.H v.n v.N₀ v.l), mult⁻¹ * pathTensor (z • A) i j = pathTensor A i j) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 3 * (2 : ℝ) ^
        discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧
      let Z := fun x : SlicePaths v.H v.n v.N₀ v.l t => mult⁻¹ * pathTensor (z • A) x.1 x.2
      0 < Fintype.card (sliceData v.H v.n v.N₀ v.l) ∧
      ‖traceVector (stationTarget v.H v.n v.N₀ v.l t) - traceVector (fun j => (v.τ (Z j)).re)‖ ≤
        (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400) ∧
      ∀ σ, ‖embeddedArray Z σ‖ ≤ ((2 : ℝ)^(W*R))^t := by
  filter_upwards [eventual_grid_multiplier p place paper hα ha k e B c] with idx hs
  obtain ⟨n, hn⟩ := hs
  intro q
  refine ⟨n, ?_⟩
  intro F _ _ _ _ _ _ _ event u m degree W R prec v fw hfield height hh t ht hu hw T bits
  obtain ⟨j,hj,b,hb,hb',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',⟨G⟩⟩ := orbit_endpoint v
  refine ⟨j,hj,b,hb,hb',corr,out,input,hr,hcorr,ho,hi,hT,ho',hi',?_⟩
  intro ops
  refine ⟨G, ?_⟩
  have hd : 0 < v.d := G.hd
  have hbits := (slice_bits v.e v.f v.A v.D v.hda v.dataEquiv hd
    (by have := v.hu; omega : 2 ≤ u) v.hd).1
  obtain ⟨d,hd₁,hd₂,hden,hden',hmul,hdisc,hint,hpath,harch⟩ :=
    hn fw hfield height hh t ht ops out input (reverseBitsEquiv (v.n*v.l))
      v.dataEquiv G (by omega) hw
  have hz : algebraMap (𝓞 F) F d ≠ 0 := by
    exact fun h => hd₂ (Subtype.ext h)
  exact ⟨d,hd₁,hd₂,hden,hden',hmul,hdisc,hint,hpath,harch,
    stationTarget_grid t ops out input v.τ (reverseBitsEquiv (v.n*v.l)) v.dataEquiv G
      (by have := v.hu; omega) hz⟩

end Q484.HeightGrid


import Q484.CompareFull.Principal
import Q484.Quant.StationActualArch
import Q484.Tensor.HeightWhole

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Criterion Q484.Tensor Q484.Quant Q484.ExtensionsFull NumberField
open scoped NumberField Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem principalRound {H m N s : ℕ} [NeZero N] {Y F : Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F]
    [Nonempty (sliceData H m N s)]
    {L : Type} [Field L] [NumberField L] [Algebra L K]
    (σ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {b : ℝ}
    (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {Ξ : Type} (letters : Ξ → Matrix I I K)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ ((((digits t u).map letters).prod i j))‖ ≤ δ)
    (hM : (N : ℝ)^m * b ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
          (waveIndices x).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥)
    (hden : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, IdealClears J ((((digits t u).map letters).prod i j)))
    (hB : 0 ≤ B) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : K →+* ℂ) i j, ‖τ ((((digits t u).map letters).prod i j))‖ ≤ B) :
    let Z := fun t u => ((digits t u).map letters).prod
    ∃ u : Fin (m*s) × Bool → ℕ → ℤ,
    ∃ v : Fin (m*s) × Bool → ℕ → K,
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      let tensor := sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C)
        word out input
      conjEmbedding σ ≠ σ ∧
      (∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t k, k ∈ waveIndices x → ∀ i j, IdealClears J (Z t (u t k) i j)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      WholeHeight bits U M T r v C out input ∧
      (∀ X Z₀ : EuclideanSpace ℂ (ReadIndex H m N s),
        (∀ i j, X (i,j) = σ (readMatrix (sliceMatrix
          ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C) word out input) (i,j))) →
        (∀ i j, Z₀ (i,j) = stationIdentity i j) →
        ‖X - Z₀‖ ≤ (2 : ℝ)^(-((U:ℝ)^400)) * ‖Z₀‖) ∧
      ∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧
        normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m*s : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
        (∀ a, IdealClears G (tensor a)) ∧
        ∀ (τ : K →+* ℂ) a, ‖τ (tensor a)‖ ≤
          (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s) := by
  intro Z
  obtain ⟨u,v,C,out,input,hne,hw,hR,hv,hc,ho,hi,hsource,hv',hc',ho',hi',herr,hjoint⟩ :=
    station_actual_arch σ imag himag bits e f A D hda ha hd' x E Z hE he hM
      hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx' J hJ hden hB hall
  exact ⟨u,v,C,out,input,hne,hw,hR,hv,hc,ho,hi,hsource,hv',hc',ho',hi',
    ⟨hv',hc',ho',hi'⟩,principalRead σ _ out input (by positivity) herr,hjoint⟩

end Q484.CompareFull

import Q484.CompareFull.PrincipalReady
import Q484.CompareFull.PrincipalDigits

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Criterion Q484.Tensor Q484.Quant Q484.ExtensionsFull NumberField
open Q484.MovingCompare Q484.Scales Q484.Readout Filter
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192

theorem principalAssembly {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    {L : Type} [Field L] [NumberField L] [Algebra L K]
    (σ₀ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {Wexp budget : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^Wexp)
    (hd : ∀ i j, ‖D i j‖ ≤ (2:ℝ)^Wexp)
    (hW : 0 ≤ Wexp) (hH : 0 < H) (hn : 0 < n)
    (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥) {size : ℝ} (hs : 0 ≤ size)
    (hden : ∀ t l, boundedLetter m l → ∀ i j, IdealClears den (Z (encode t l) i j))
    (hall : ∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤ size)
    (hsize : ((Fintype.card I : ℝ) * size + 1)^(k * (3 * 2^k)) ≤ (2:ℝ)^budget)
    (hlog : ((k * (3 * 2^k) : ℕ):ℝ) * normalizedLogNorm den ≤ budget * Real.log 2)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤
            1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    let ρ := (Fintype.card I : ℝ) / smoothR m^10

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ,
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m d).map (encode t)) ∧
    let U := auxU k m
    let M := gridM U ⌊Wexp⌋₊
    let r := coordinateRank H n N s x ρ
    let T := gridT U ⌈budget⌉₊
    let bits := gridBits U ⌊Wexp⌋₊ ⌈budget⌉₊
    let B := (2:ℝ)^budget
    r ≤ Fintype.card I/(2*U^500) ∧ (r:ℝ) ≤ (Fintype.card I:ℝ) / gridZ (m) ∧
    r ≤ 2^U ∧ 2*U+2*M+T+1+2 ≤ bits ∧ ((waveIndices x).card:ℝ)*B ≤ 2^T ∧
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ normalizedLogNorm J ≤ budget * Real.log 2 ∧
    let Z := fun t u => ((digits t u).map Z).prod
    ∃ u : Fin (n*s) × Bool → ℕ → ℤ,
    ∃ v : Fin (n*s) × Bool → ℕ → K,
    ∃ C : Fin (n*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H n N s) I K, ∃ input : Matrix I (sliceEndpoint H n N s) K,
      let tensor := sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C)
        word out input
      conjEmbedding σ₀ ≠ σ₀ ∧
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
      (∀ X Z₀ : EuclideanSpace ℂ (ReadIndex H n N s),
        (∀ i j, X (i,j) = σ₀ (readMatrix (sliceMatrix
          ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C) word out input) (i,j))) →
        (∀ i j, Z₀ (i,j) = stationIdentity i j) →
        ‖X - Z₀‖ ≤ (2 : ℝ)^(-((U:ℝ)^400)) * ‖Z₀‖) ∧
      ∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧
        normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((n*s : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
        (∀ a, IdealClears G (tensor a)) ∧
        ∀ (τ : K →+* ℂ) a, ‖τ (tensor a)‖ ≤
          (Fintype.card I : ℝ)^(n*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(n*s) := by
  filter_upwards [principalDigits scale hk d, principalReady scale hk] with i dig ready
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
    full idx e key v H₀ rest b f A D hda hA U V huv hvu L _ _ _ σ₀ imag himag r B δ hB hδ
    Ξ Z encode Wexp budget ha hd hW hH hn hdim hwidth den hne size hs hden hall hsize hlog hε
    window ρ e₀ C R q P heq hm hi hr hP hsplit
  obtain ⟨digits,E,hE,he,hlen,hmem,hrep⟩ :=
    dig W full idx e key v H₀ rest b f A D hda hA U V huv hvu σ₀.toRingHom r B δ hB hδ
      Z encode _ hε heq hm hi hr hP hsplit
  obtain ⟨sz⟩ := principalWordSize x Z encode digits hlen hmem den hne hs hden hall hsize hlog
  exact ⟨digits,hlen,hmem,hrep,ready σ₀ imag himag e f A D hda ha hd hW hH hn hdim hwidth
    E Z digits hE he sz⟩

end Q484.CompareFull


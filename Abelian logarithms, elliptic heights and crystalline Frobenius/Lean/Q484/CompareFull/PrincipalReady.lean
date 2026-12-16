import Q484.CompareFull.PrincipalRound
import Q484.CompareFull.PrincipalScale
import Q484.MovingCompare.OrbitConditioned
import Q484.MovingCompare.WordSize
import Q484.MovingCompare.OrbitRegisterSlice

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Criterion Q484.Tensor Q484.Quant Q484.ExtensionsFull NumberField
open Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem principalReady {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
    let U := auxU k (seq i)
    let N := (seq i)^k
    let s := gridS k (seq i)
    let x := gridY (seq i)
    ∀ {H m : ℕ} [NeZero N] {Y F : Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    {L : Type} [Field L] [NumberField L] [Algebra L K]
    (σ : K →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {W budget : ℝ},
    D * A = 1 → (∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) → (∀ i j, ‖D i j‖ ≤ (2:ℝ)^W) →
    0 ≤ W → 0 < H → 0 < m → Fintype.card I ≤ 2^(U/2) → m*s+1 ≤ U →
    ∀ (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {Ξ : Type} (letters : Ξ → Matrix I I K)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ),
    let E₀ := ⌊W⌋₊
    let A₀ := ⌈budget⌉₊
    let M := gridM U E₀
    let P := gridP U E₀
    let δ := 1 / (2:ℝ)^(P+U+2)
    let ρ := (Fintype.card I:ℝ) / smoothR (seq i)^10
    let r := coordinateRank H m N s x ρ
    let T := gridT U A₀
    let bits := gridBits U E₀ A₀
    let B := (2:ℝ)^budget
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) →
    (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (((digits t u).map letters).prod i j)‖ ≤ δ) →
    WordSize (n := m) (l := s) x letters digits budget B →
    r ≤ Fintype.card I/(2*U^500) ∧ (r:ℝ) ≤ (Fintype.card I:ℝ) / gridZ (seq i) ∧
    r ≤ 2^U ∧ 2*U+2*M+T+1+2 ≤ bits ∧ ((waveIndices x).card:ℝ)*B ≤ 2^T ∧
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ normalizedLogNorm J ≤ budget * Real.log 2 ∧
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
  filter_upwards [principalScale scale hk, eventual_orbit_register_slice scale hk 1]
    with i hscale hdy
  intro U N s x H m _ Y F K I _ _ _ _ _ _ _ _ L _ _ _ σ imag himag e f A D W budget
    hda ha hd hW hH hn hdim hwidth E Ξ letters digits E₀ A₀ M P δ ρ r T bits B hE he size
  have hB : B ≤ (2:ℝ)^A₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  obtain ⟨hsmall,hsize,hrank,hrd,hbits,hu,hm,hp,hx,hx',hr',hrZ⟩ :=
    hscale e f hda hH hn hdim E₀ A₀ hB
  have hu' : 1024 ≤ U := hu
  have hM := (orbit_conditioned e f A D hda hH (by omega : 2 ≤ U)
    hdim hW le_rfl ha hd).2.2.2
  have htest : 2^s ≤ N := hdy.2.1
  letI : Nonempty (sliceData H m N s) := (orbit_register_slice (m := m) hH htest).1
  obtain ⟨J,hJ,hden,hall,hlog⟩ := size.bounds
  have hb : 2*U+2*M+T+1+2 ≤ bits := by
    have h : P+U+(2*U+2*M+T+1)+4 ≤ bits := hbits
    omega
  have hs : ((waveIndices x).card:ℝ)*B ≤ 2^T :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold δ; positivity : 0 ≤ δ))
      (Nat.cast_nonneg _)).trans hsize
  exact ⟨hr',hrZ,hrd,hb,hs,J,hJ,hlog,
    principalRound σ imag himag bits e f A D hda ha hd x E letters digits
      hE he hM hsmall hsize hrank hrd hbits hdim hwidth hu hm hp hx hx' J hJ hden size.nonneg hall⟩

end Q484.CompareFull

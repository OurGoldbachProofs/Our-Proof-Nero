import Q484.Smooth.JointWholeGrid
import Q484.Criterion.SingleEmbedding

namespace Q484.Quant
open Q484.Smooth Q484.Compression Q484.Criterion NumberField
open scoped NumberField Classical

/- Preserve the absolute estimate from rounded_grid at each step.
The relative version adds the Frobenius norm of the exact test. -/

set_option maxHeartbeats 1800000 in
private theorem arithmetic_grid_absolute {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) [Nonempty (sliceData H m N s)] (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (D : Fin (m*s) × Bool → Matrix I I ℂ)
    (A : Fin (m*s) × Bool → Matrix I I K)
    {δ ε B : ℝ} {U M P r : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (ha : ∀ t j k, ‖D t j k - σ (A t j k)‖ ≤ δ)
    (hrank : ∀ t, (L * Matrix.diagonal (gridValue N s m H x t) * R - D t).rank ≤ r)
    (hsize : ∀ t j k, ‖(L * Matrix.diagonal (gridValue N s m H x t) * R - D t) j k‖ ≤ B)
    (hround : (r : ℝ) * (1 * (2 / (2 : ℝ)^bits) +
      (2 / (2 : ℝ)^bits) * (B + 2 / (2 : ℝ)^bits)) ≤ ε)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : δ+ε ≤ 1 / 2^P)
    (hb : 2 / (2 : ℝ)^bits ≤ δ+ε)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (B + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK (A+C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) := by
  choose F G hfg using fun t => boundedRankFactor _ (hrank t) (hsize t)
  obtain ⟨C,hC⟩ := gaussianDyadicRoundCorrections σ ii hii bits F G
    (fun t => (hfg t).2.1) (fun t => (hfg t).2.2) (ε := ε) (by simpa using hround)
  have hc (t) (j k : I) : ‖σ (C t j k) -
      (L * Matrix.diagonal (gridValue N s m H x t) * R - D t) j k‖ ≤ ε := by
    rw [← (hfg t).1]
    exact (hC t).2.1 j k
  obtain ⟨out,input,ho,hi,hoB,hiB,hf⟩ := rounded_grid σ ii hii bits N s m H x L R D A C
    hRL hl hr ha hc hd hn hδ hε he hb hu hm hp hx hx'
  refine ⟨C,out,input,fun t τ => by simpa using (hC t).1 τ,
    fun t => (hC t).2.2.1,ho,hi,
    fun t τ j k => by simpa using (hC t).2.2.2 τ j k,hoB,hiB,?_⟩
  simpa only [sliceK_map_add] using hf


set_option maxHeartbeats 1800000 in
private theorem grid_from_rank_absolute {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) [Nonempty (sliceData H m N s)] (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (D : Fin (m*s) × Bool → Matrix I I ℂ)
    (A : Fin (m*s) × Bool → Matrix I I K)
    {U M P r T : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (ha : ∀ t j k, ‖D t j k - σ (A t j k)‖ ≤ 1 / 2^(P+1))
    (hrank : ∀ t, (L * Matrix.diagonal (gridValue N s m H x t) * R - D t).rank ≤ r)

    (hD : ∀ t j k, ‖D t j k‖ ≤ 2^T)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK (A+C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) := by
  have hX : Fintype.card (testGrid H m N) ≤ 2^U :=
    (gridCard L R hRL).trans (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hprod,hsingle,_⟩ := round_precision hrd
    (by positivity : (0:ℝ) ≤ 2^(2*U+2*M+T+1)) (le_refl _) hbits
  have hsize := fun t => residual_entry_bound L (gridValue N s m H x t) R (D t)
    hX hl (gridValue_bound N s m H (tail_scale hu hx hx').1 t) hr (hD t)
  have half : 1 / (2:ℝ)^(P+1) + 1 / 2^(P+1) ≤ 1 / 2^P := by
    rw [pow_succ]
    exact le_of_eq (by ring)
  exact arithmetic_grid_absolute σ ii hii bits N s m H x L R D A hRL hl hr ha hrank hsize
    hprod hd hn (by positivity) (by positivity) half
    (hsingle.trans (le_add_of_nonneg_right (by positivity))) hu hm hp hx hx'



set_option maxHeartbeats 1800000 in
private theorem grid_from_terms_absolute {K I J : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) [Nonempty (sliceData H m N s)] (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (q : Finset J) (w : Fin (m*s) × Bool → J → ℂ)
    (D : Fin (m*s) × Bool → J → Matrix I I ℂ)
    (A : Fin (m*s) × Bool → J → Matrix I I K)
    {δ B : ℝ} {U M P r T : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (hw : ∀ t k, ‖w t k‖ ≤ 1)
    (he : ∀ t k, k ∈ q → ∀ i j, ‖D t k i j - σ (A t k i j)‖ ≤ δ)
    (ha : ∀ t k, k ∈ q → ∀ i j, ‖σ (A t k i j)‖ ≤ B)
    (hsmall : (q.card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hrank : ∀ t, (L * Matrix.diagonal (gridValue N s m H x t) * R -
      ∑ k ∈ q, w t k • D t k).rank ≤ r)
    (hD : ∀ t i j, ‖(∑ k ∈ q, w t k • D t k) i j‖ ≤ 2^T)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ v : Fin (m*s) × Bool → J → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK ((fun t => ∑ k ∈ q, v t k • A t k) + C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) := by
  obtain ⟨v,hv,hv',herr⟩ := weighted_station_round σ ii hii bits q w D A hw he ha
  refine ⟨v,hv,hv',?_⟩
  exact grid_from_rank_absolute σ ii hii bits N s m H x L R
    (fun t => ∑ k ∈ q, w t k • D t k) (fun t => ∑ k ∈ q, v t k • A t k)
    hRL hl hr (fun t i j => (herr t i j).trans hsmall) hrank hD hrd hbits
    hd hn hu hm hp hx hx'



set_option maxHeartbeats 2400000 in
private theorem whole_grid_from_shifts_absolute {H m N s : ℕ} [NeZero N] {Y F : Type*}
    {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F]
    [Nonempty (sliceData H m N s)]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {b : ℝ}
    (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
    (hz : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖σ (Z t u i j)‖ ≤ B)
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
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ u : Fin (m*s) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
    ∃ v : Fin (m*s) × Bool → ℕ → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) := by
  obtain ⟨hRL,hl,hr,hw⟩ := full_rank_transfer e f A D hda ha hd' x hx E ρ hE
  choose w u hwu using hw
  refine ⟨u,fun t => (hwu t).2.1,?_⟩
  refine grid_from_terms_absolute σ ii hii bits N s m H x (fullGridLeft e f A)
    (fullGridRight e f D) (waveIndices x) w (fun t k => E t (u t k))
    (fun t k => Z t (u t k)) hRL (fun i j => (hl i j).trans hM)
    (fun i j => (hr i j).trans hM) (fun t => (hwu t).1)
    (fun t k hk => he t _ ((hwu t).2.1 k hk))
    (fun t k hk => hz t _ ((hwu t).2.1 k hk)) hsmall ?_ ?_ hrd hbits hd hn hu hm hp hx hx'
  · intro t
    exact (Nat.cast_le (α := ℝ)).mp ((hwu t).2.2.trans (hrank t))
  · intro t i j
    exact (weighted_entry_norm (waveIndices x) (w t) (fun k => E t (u t k))
      (fun k => (Z t (u t k)).map σ) (fun k _ => (hwu t).1 k)
      (fun k hk => he t _ ((hwu t).2.1 k hk))
      (fun k hk => hz t _ ((hwu t).2.1 k hk)) i j).trans hsize



set_option maxHeartbeats 3500000 in
theorem station_actual_arch {H m N s : ℕ} [NeZero N] {Y F : Type}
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
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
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
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : K →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B) :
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
      Real.sqrt (∑ a, ‖σ (tensor a) - exactTest N s m H a‖^2) ≤
        (2 : ℝ)^(-((U:ℝ)^400)) ∧
      ∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧
        normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m*s : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
        (∀ a, IdealClears G (tensor a)) ∧
        ∀ (τ : K →+* ℂ) a, ‖τ (tensor a)‖ ≤
          (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s) := by
  obtain ⟨hne,ii,hii⟩ := singleEmbeddingChoice imag himag σ
  obtain ⟨u,hu',v,hv,hv',C,out,input,hcR,hc,ho,hi,hc',ho',hi',hf⟩ :=
    whole_grid_from_shifts_absolute σ.toRingHom ii hii bits e f A D hda ha hd' x E Z hE he (fun t u h => hall t u h σ.toRingHom) hM
      hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx'
  refine ⟨u,v,C,out,input,hne,hu',hcR,hv,hc,ho,hi,
    fun t k hk => hden t _ (hu' t k hk),hv',hc',ho',hi',?_,?_⟩
  · rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Nat.cast_pow U 400, Real.rpow_natCast, ← one_div]
    exact hf
  have h := grid_joint_size (waveIndices x) v (fun t k => Z t (u t k)) C out input
    (natCast_span_ne_bot (by positivity : 0 < (2:ℕ)^bits)) hJ hv
    (fun t k hk => hden t _ (hu' t k hk)) hc ho hi
    (by positivity : 0 ≤ 1 + 2 / (2 : ℝ)^bits) hB
    (by positivity : 0 ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (by positivity : 0 ≤ 2^M + 2 / (2 : ℝ)^bits)
    hv' (fun t k hk => hall t _ (hu' t k hk)) hc' ho' hi'
  simp only [normalizedLogNorm_natCast] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h

end Q484.Quant


import Q484.Smooth.GridFromTerms
import Q484.Smooth.WeightedNorm
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
open Q484.Compression
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem grid_from_shifts {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*}
    {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    [Nonempty (sliceData H m N s)]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)
    {b : Fin m → ℝ}
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (ha : ∀ j i k, ‖A j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
    (hz : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖σ (Z t u i j)‖ ≤ B)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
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
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
  obtain ⟨hRL,hl,hr,hw⟩ := wave_rank_transfer e f A D hda had ha hd' x hx E ρ hE
  choose w u hwu using hw
  refine ⟨u,fun t => (hwu t).2.1,?_⟩
  refine grid_from_terms σ ii hii bits N s m H x (gridLeft e (waveLeft f A))
    (gridRight e (waveRight f D)) (waveIndices x) w (fun t k => E t (u t k))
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

end Q484.Smooth


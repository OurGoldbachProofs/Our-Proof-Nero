import Q484.Smooth.RoundedGrid
import Q484.Smooth.FamilyRound
import Q484.Smooth.RankFactor
import Q484.Smooth.Relative
import Q484.Smooth.KSlice

namespace Q484.Smooth
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem arithmetic_grid {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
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
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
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
  simpa only [sliceK_map_add] using
    (exactTest_relative N s m H U (fun a => σ (sliceK (A+C) word out input a))
      (by simpa only [sliceK_map_add] using hf))

end Q484.Smooth


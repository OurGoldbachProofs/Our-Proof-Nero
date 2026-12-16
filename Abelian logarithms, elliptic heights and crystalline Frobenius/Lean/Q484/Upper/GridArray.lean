import Q484.Upper.GridIndex
import Q484.Smooth.ArithmeticGrid

namespace Q484.Upper
open Q484.Smooth Q484.Spectral
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem gridArray {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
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
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) {d : ℕ} (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s) :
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
      arrayNorm ((fun j => σ (sliceK (A+C) word out input (gridIndex w e j))) -
          identityEntry (m*s) d) ≤
        1 / (2 : ℝ)^(U^400) * arrayNorm (identityEntry (m*s) d) := by
  obtain ⟨C,out,input,rank,denC,denO,denI,szC,szO,szI,h⟩ :=
    arithmetic_grid σ ii hii bits N s m H x L R D A hRL hl hr ha hrank hsize hround
      hd hn hδ hε he hb hu hm hp hx hx'
  exact ⟨C,out,input,rank,denC,denO,denI,szC,szO,szI,
    gridIndex_error w e (fun j => σ (sliceK (A+C) word out input j)) _ h⟩

end Q484.Upper

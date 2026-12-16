import Q484.Smooth.ArithmeticGrid
import Q484.Smooth.RoundPrecision
import Q484.Smooth.ResidualBound
namespace Q484.Smooth
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem grid_from_rank {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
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
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
  have hX : Fintype.card (testGrid H m N) ≤ 2^U :=
    (gridCard L R hRL).trans (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hprod,hsingle,_⟩ := round_precision hrd
    (by positivity : (0:ℝ) ≤ 2^(2*U+2*M+T+1)) (le_refl _) hbits
  have hsize := fun t => residual_entry_bound L (gridValue N s m H x t) R (D t)
    hX hl (gridValue_bound N s m H (tail_scale hu hx hx').1 t) hr (hD t)
  have half : 1 / (2:ℝ)^(P+1) + 1 / 2^(P+1) ≤ 1 / 2^P := by
    rw [pow_succ]
    exact le_of_eq (by ring)
  exact arithmetic_grid σ ii hii bits N s m H x L R D A hRL hl hr ha hrank hsize
    hprod hd hn (by positivity) (by positivity) half
    (hsingle.trans (le_add_of_nonneg_right (by positivity))) hu hm hp hx hx'

end Q484.Smooth


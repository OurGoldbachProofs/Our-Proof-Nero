import Q484.Quant.StationActualArchScale
import Q484.ExtensionsFull.Node
import Q484.Smooth.IdealNorm

namespace Q484.CompareFull
open Q484.Tensor Q484.Smooth Q484.Quant Q484.ExtensionsFull
open scoped Classical NumberField
set_option maxHeartbeats 1500000

theorem heightRead {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    {H m N s U M T bits r w : ℕ} {B : ℝ}
    (ops : Fin (m*s) × Bool → Matrix I I K)
    (out : Matrix (sliceEndpoint H m N s) I K)
    (input : Matrix I (sliceEndpoint H m N s) K)
    (G : Ideal (𝓞 K))
    (hclear : ∀ a, IdealClears G (sliceK ops word out input a))
    (hnorm : ∀ (τ : K →+* ℂ) a, ‖τ (sliceK ops word out input a)‖ ≤
      (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      ((w : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s))
    (hn : m*s+1 ≤ U) (hd : Fintype.card I ≤ 2^(U/2)) (hr : r ≤ 2^U)
    (hbits : 2*U+2*M+T+1+2 ≤ bits) (hB : 0 ≤ B) (hw : (w : ℝ)*B ≤ 2^T) :
    let samples := sliceMatrix ops word out input
    let height := normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ)
    (∀ i j, IdealClears G (readMatrix samples (i,j))) ∧
    (∀ (σ : K →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ height) ∧
    normalizedLogNorm G / Real.log 2 ≤ height := by
  intro samples height
  refine ⟨?_,?_,le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  · intro i j
    simp only [readMatrix, samples, sliceMatrix_sliceK]
    exact hclear _
  · intro σ i j
    unfold height
    apply add_le_add le_rfl
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast, pow_mul]
    refine max_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) ?_
    simp only [readMatrix, samples, sliceMatrix_sliceK]
    exact (hnorm σ.toRingHom _).trans (station_arch_finite hn hd hr hbits hB hw)

end Q484.CompareFull

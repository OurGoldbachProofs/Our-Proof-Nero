import Q484.Upper.GridSize
import Q484.Smooth.WaveTransfer

namespace Q484.Upper
open Q484.Smooth Q484.Spectral

private theorem nodeStation {U M T bits r : ℕ} {c B : ℝ}
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hs : c * B ≤ 2^T) :
    c * ((1 + 2 / (2 : ℝ)^bits) * B) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)
      ≤ (2 : ℝ)^(3*U+2*M+T+4) := by
  have h : 2 / (2 : ℝ)^bits ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  have h1 : 1 + 2 / (2 : ℝ)^bits ≤ 2 := by linarith
  have h2 : (2 : ℝ)^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits ≤ 2^(2*U+2*M+T+1+1) := by
    rw [pow_succ _ (2*U+2*M+T+1)]
    linarith [show (1 : ℝ) ≤ 2^(2*U+2*M+T+1) from one_le_pow₀ (by norm_num)]
  have h3 : (r : ℝ) ≤ 2^U := by exact_mod_cast hr
  have h4 : c * ((1 + 2 / (2 : ℝ)^bits) * B) ≤ 2^(3*U+2*M+T+3) := by
    rw [mul_left_comm]
    refine (mul_le_mul h1 hs (by positivity) (by norm_num)).trans ?_
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 := mul_le_mul (mul_le_mul h3 h1 (by positivity) (by positivity)) h2
    (by positivity) (by positivity)
  rw [← pow_succ, ← pow_add, show U+1+(2*U+2*M+T+1+1) = 3*U+2*M+T+3 by omega] at h5
  rw [pow_succ _ (3*U+2*M+T+3)]
  linarith only [h4, h5]

set_option maxHeartbeats 1200000 in
theorem nodeEnvelope {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    {U M T bits r m s W : ℕ} {x B : ℝ} (base : J → K)
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hd : Fintype.card I ≤ 2^(U/2))
    (hB : 0 ≤ B) (hs : ((waveIndices x).card : ℝ) * B ≤ 2^T)
    (hc : Real.sqrt (Fintype.card J) ≤ (2 : ℝ)^U)
    (hW : U + U*(m*s+1) + (M+1)*2 + (3*U+2*M+T+4)*(m*s) + 1 ≤ W)
    (hall : ∀ (τ : K →+* ℂ) j, ‖τ (base j)‖ ≤
      (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s)) :
    ∀ τ : K →ₐ[ℚ] ℂ, arrayNorm (fun j => τ (base j)) + 1 ≤ (2 : ℝ)^W := by
  intro τ
  have hd' : (Fintype.card I : ℝ) ≤ 2^U := by
    exact_mod_cast hd.trans (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : U/2 ≤ U))
  have hm : 2^M + 2 / (2 : ℝ)^bits ≤ 2^(M+1) := by
    have h : 2 / (2 : ℝ)^bits ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
    rw [pow_succ]
    linarith [show (1 : ℝ) ≤ 2^M from one_le_pow₀ (by norm_num)]
  have ha := nodeStation (M := M) hb hr (Nat.cast_nonneg _) hB hs
  let n := U*(m*s+1) + (M+1)*2 + (3*U+2*M+T+4)*(m*s)
  have hentry (j : J) : ‖τ (base j)‖ ≤ (2 : ℝ)^n := by
    refine (hall τ.toRingHom j).trans ?_
    unfold n
    rw [pow_add _ (U*(m*s+1)+(M+1)*2), pow_add _ (U*(m*s+1)),
      pow_mul _ U (m*s+1), pow_mul _ (M+1) 2, pow_mul _ (3*U+2*M+T+4) (m*s)]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hd' _)
      (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
  have hnorm : arrayNorm (fun j => τ (base j)) ≤ (2 : ℝ)^(U+n) := by
    have h := arrayNorm_of_uniform_error (fun j => τ (base j)) 0 ((2 : ℝ)^n)
      (by positivity) (fun j => by simpa using hentry j)
    rw [pow_add]
    simpa using h.trans (mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2^n))
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by unfold n; omega : U+n+1 ≤ W))
  rw [pow_succ]
  linarith [show (1 : ℝ) ≤ 2^(U+n) from one_le_pow₀ (by norm_num)]

theorem nodeEnvelope_real {K J : Type} [Field K] [NumberField K] [Fintype J]
    {n : ℕ} {W : ℝ} (base : J → K) (hw : (n : ℝ) ≤ W)
    (h : ∀ τ : K →ₐ[ℚ] ℂ, arrayNorm (fun j => τ (base j)) + 1 ≤ (2 : ℝ)^n) :
    ∀ τ : K →ₐ[ℚ] ℂ, arrayNorm (fun j => τ (base j)) + 1 ≤ (2 : ℝ)^W := by
  intro τ
  refine (h τ).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw

end Q484.Upper

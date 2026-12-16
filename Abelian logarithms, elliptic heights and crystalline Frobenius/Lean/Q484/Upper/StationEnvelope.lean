import Q484.Smooth.WaveTransfer
import Q484.Compression.ChainOutput

namespace Q484.Upper
open Q484.Smooth Q484.Compression

set_option maxHeartbeats 1600000 in
theorem stationEnvelope {K X S Λ J : Type} [Field K] [Fintype X]
    {U M T bits r : ℕ} {B δ x W : ℝ}
    (terms : S → List (K × List Λ)) (corr : S → Matrix X X K)
    (out : Matrix J X K) (input : Matrix X J K)
    (hb : 1 ≤ bits) (hr : r ≤ 2^U) (hd : Fintype.card X ≤ 2^(U/2))
    (hB : 1 ≤ B) (hd₀ : 0 ≤ δ) (hd₁ : δ ≤ 1)
    (hs : ((waveIndices x).card : ℝ) * B ≤ 2^T)
    (hW : ((3*U+2*M+2*T+5 : ℕ) : ℝ) ≤ W)
    (hc : ∀ t (τ : K →+* ℂ) j k, ‖τ (corr t j k)‖ ≤
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (ho : ∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hi : ∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (ht : ∀ (τ : K →+* ℂ) (n : ℕ) (R : ℝ), 0 ≤ R → ∀ a,
      stationCost n R ((terms a).map fun c => (τ c.1, c.2)) ≤
        ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((n : ℝ) * 2 * R))) :
    let P := ((waveIndices x).card : ℝ) *
      ((1 + 2 / (2 : ℝ)^bits) * ((Fintype.card X : ℝ) * 2 * (B + δ)))
    let C := (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)
    0 ≤ P ∧ P ≤ (2 : ℝ)^W ∧ (2 : ℝ)^M + 2 / (2 : ℝ)^bits ≤ (2 : ℝ)^W ∧
    (∀ (τ : K →+* ℂ) a j k, ‖τ (corr a j k)‖ ≤ C) ∧
    P * (B + δ) + C ≤ (2 : ℝ)^W ∧
    (∀ (τ : K →+* ℂ) a b, ‖τ (out a b)‖ ≤ (2 : ℝ)^W) ∧
    (∀ (τ : K →+* ℂ) a b, ‖τ (input a b)‖ ≤ (2 : ℝ)^W) ∧
    (∀ (τ : K →+* ℂ) a, stationCost (Fintype.card X) (B + δ)
      ((terms a).map fun c => (τ c.1, c.2)) ≤ P) := by
  intro P C
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hbits : 2 / (2 : ℝ)^bits ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  have hw : 1 + 2 / (2 : ℝ)^bits ≤ 2 := by linarith
  have hcard : (Fintype.card X : ℝ) ≤ 2^U := by
    exact_mod_cast hd.trans (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : U/2 ≤ U))
  have h1 : (1 : ℝ) ≤ (waveIndices x).card := by
    exact_mod_cast (show 1 ≤ (waveIndices x).card by simp [waveIndices])
  have h2 : B ≤ 2^T := (le_mul_of_one_le_left hB₀ h1).trans hs
  have h3 : B + δ ≤ 2 * B := by linarith
  have h4 : B + δ ≤ (2 : ℝ)^(T+1) := by rw [pow_succ]; linarith
  have hp : 0 ≤ P := by unfold P; positivity
  have hp' : P ≤ (2 : ℝ)^(U+T+3) := by
    unfold P
    calc
      _ ≤ ((waveIndices x).card : ℝ) * (2 * ((2 : ℝ)^U * 2 * (2 * B))) := by gcongr
      _ = 2^U * (((waveIndices x).card : ℝ) * B) * 2^3 := by ring
      _ ≤ (2 : ℝ)^U * 2^T * 2^3 := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]
  have hpow (n : ℕ) (hn : n ≤ 3*U+2*M+2*T+5) : (2 : ℝ)^n ≤ (2 : ℝ)^W := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Nat.cast_le.mpr hn).trans hW)
  have hends : (2 : ℝ)^M + 2 / (2 : ℝ)^bits ≤ (2 : ℝ)^W := by
    refine le_trans ?_ (hpow (M+1) (by omega))
    rw [pow_succ]
    linarith [show (1 : ℝ) ≤ 2^M from one_le_pow₀ (by norm_num)]
  refine ⟨hp, hp'.trans (hpow _ (by omega)), hends, fun τ a => hc a τ, ?_,
    fun τ a b => (ho τ a b).trans hends, fun τ a b => (hi τ a b).trans hends,
    fun τ => ht τ (Fintype.card X) (B + δ) (by positivity)⟩
  have hleft : P * (B + δ) ≤ (2 : ℝ)^(3*U+2*M+2*T+4) := by
    refine (mul_le_mul hp' h4 (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hright : C ≤ (2 : ℝ)^(3*U+2*M+2*T+4) := by
    have hr' : (r : ℝ) ≤ 2^U := by exact_mod_cast hr
    have hh : (2 : ℝ)^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits ≤ 2^(2*U+2*M+T+1+1) := by
      rw [pow_succ _ (2*U+2*M+T+1)]
      linarith [show (1 : ℝ) ≤ 2^(2*U+2*M+T+1) from one_le_pow₀ (by norm_num)]
    refine (mul_le_mul (mul_le_mul hr' hw (by positivity) (by positivity)) hh
      (by positivity) (by positivity)).trans ?_
    rw [← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ (hpow _ le_rfl)
  rw [pow_succ _ (3*U+2*M+2*T+4)]
  linarith only [hleft, hright]

end Q484.Upper

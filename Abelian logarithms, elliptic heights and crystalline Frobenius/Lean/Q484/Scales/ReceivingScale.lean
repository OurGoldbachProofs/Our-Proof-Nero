import Q484.Scales.UpperEnvelope

namespace Q484.Scales
open Filter

theorem PaperScale.receiving_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i:ℝ)*smoothR (m i)^C
      ∀ (f d z : ℝ) (t w : ℕ), f ≤ W → d ≤ (U:ℝ)^200 → z ≤ W →
        t ≤ U^100 → w ≤ U^350+2 →
        f+d+z*t+w ≤ (upperQ a (m i) (D i):ℝ) := by
  filter_upwards [h.upper_envelope hk ha C] with i hi
  intro U W f d z t w hf hd hz ht hw
  obtain ⟨hu,_,_,_,_,hq⟩ := hi
  have hu' : 1 ≤ (U:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 8) hu
  have hw' : (w:ℝ) ≤ (U:ℝ)^350 + 2 := by exact_mod_cast hw
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have ht' : (t:ℝ) ≤ (U:ℝ)^100 := by exact_mod_cast ht
  have hz' := (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg t)).trans
    (mul_le_mul_of_nonneg_left ht' hW)
  change 8 * (W + W*(U:ℝ)^100 + (U:ℝ)^350) ≤ _ at hq
  linarith only [hq,hf,hd,hz',hw',hW,mul_nonneg hW (pow_nonneg (Nat.cast_nonneg U) 100),
    pow_le_pow_right₀ hu' (by decide : 200 ≤ 350),one_le_pow₀ hu' (n := 350)]

end Q484.Scales

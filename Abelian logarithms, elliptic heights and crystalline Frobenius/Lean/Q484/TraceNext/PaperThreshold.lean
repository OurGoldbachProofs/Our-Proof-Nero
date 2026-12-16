import Q484.TraceNext.LocalThreshold

namespace Q484.TraceNext
open Q484.Scales

/-- The smaller proper jet order suffices even after rounding the doubled scale. -/
theorem paperThreshold (m slots full dirs : ℕ)
    (hR : (3:ℝ)^18 ≤ smoothR m)
    (hs : (slots:ℝ) ≤ smoothR m)
    (hf : (full:ℝ)*(1+dirs) ≤ smoothR m) :
    let R := smoothR m
    let r := ⌈2*R⌉₊
    2*R ≤ r ∧ 2 ≤ r ∧ r^18 * (slots*m) ≤ ⌈(m:ℝ)*R^20⌉₊ ∧
      ((2*r^3*full*(1+dirs) : ℕ):ℝ) ≤ R^16 ∧
      ∀ x y : ℕ, R^18 * x ≤ y → 2 * r^3 * x ≤ y := by
  intro R r
  have h3 : 3 ≤ R := le_trans (by norm_num : (3:ℝ) ≤ 3^18) hR
  have h1 : 1 ≤ R := by linarith
  have h4 : R ≤ R^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
  obtain ⟨hr, hr2, _, hsize, hfrac⟩ :=
    localThreshold m slots full dirs h3 (hs.trans h4) (hf.trans h4)
  refine ⟨hr, hr2, ?_, hsize, hfrac⟩
  have hceil : (r:ℝ) ≤ 3*R := localCeil_le_three R h1
  have h0 : 0 < R := zero_lt_one.trans_le h1
  have he : (r:ℝ)^18 * ((slots:ℝ)*m) ≤ (⌈(m:ℝ)*R^20⌉₊:ℝ) := by
    calc
      _ ≤ (3*R)^18 * (R*m) := mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _)
        (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = 3^18 * (R^19*(m:ℝ)) := by ring
      _ ≤ R * (R^19*(m:ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = (m:ℝ)*R^20 := by ring
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast he

end Q484.TraceNext

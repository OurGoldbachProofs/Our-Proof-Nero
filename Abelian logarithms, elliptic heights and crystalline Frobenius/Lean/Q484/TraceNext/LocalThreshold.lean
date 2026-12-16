import Q484.Scales.PaperDefs

namespace Q484.TraceNext
open Q484.Scales

theorem localCeil_le_three (R : ℝ) (hR : 1 ≤ R) :
    (⌈2*R⌉₊:ℝ) ≤ 3*R := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*R by linarith)
  linarith

/-- Budget for the larger ambient jet order. -/
theorem localThreshold (m slots full dirs : ℕ)
    (hR : 3 ≤ smoothR m)
    (hs : (slots:ℝ) ≤ smoothR m ^ 4)
    (hf : (full:ℝ)*(1+dirs) ≤ smoothR m ^ 4) :
    let R := smoothR m
    let r := ⌈2*R⌉₊
    2*R ≤ r ∧ 2 ≤ r ∧ r^18 * (slots*m) ≤ jetOrder m ∧
      ((2*r^3*full*(1+dirs) : ℕ):ℝ) ≤ R^16 ∧
      ∀ x y : ℕ, R^18 * x ≤ y → 2 * r^3 * x ≤ y := by
  intro R r
  have h1 : 1 ≤ R := by unfold R; linarith
  have h0 : 0 < R := zero_lt_one.trans_le h1
  have hr : 2*R ≤ r := Nat.le_ceil _
  have hr' : (r:ℝ) ≤ R^2 := by
    have h : (r:ℝ) ≤ 3*R := localCeil_le_three R h1
    have h3 : 3 ≤ R := hR
    nlinarith
  have hsmall : 2 * (r:ℝ)^3 ≤ R^7 := by
    calc
      _ ≤ R * (R^2)^3 := mul_le_mul (by change 3 ≤ R at hR; linarith)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' _) (by positivity) h0.le
      _ = _ := by ring
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ r by linarith)
  · have he : (r:ℝ)^18 * ((slots:ℝ)*m) ≤ (jetOrder m:ℝ) := by
      calc
        _ ≤ (R^2)^18 * (R^4*m) := mul_le_mul
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' _)
          (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) (by positivity) (by positivity)
        _ = (m:ℝ) * R^40 := by ring
        _ ≤ _ := Nat.le_ceil _
    exact_mod_cast he
  · push_cast
    rw [mul_assoc]
    exact (mul_le_mul hsmall hf (by positivity) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide))
  · intro x y h
    have hle := hsmall.trans (pow_le_pow_right₀ h1 (by decide : 7 ≤ 18))
    exact_mod_cast (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg x)).trans h

end Q484.TraceNext

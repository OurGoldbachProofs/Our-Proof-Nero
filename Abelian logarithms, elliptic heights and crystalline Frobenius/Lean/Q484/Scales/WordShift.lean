import Mathlib

namespace Q484.Scales

theorem word_shift {x y z W B α : ℝ} {dim core w d bits : ℕ}
    (hx : 4 ≤ x) (hy : x ≤ y) (hW : 0 ≤ W) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hdim : (dim:ℝ) ≤ 2^x) (hcore : (core:ℝ) ≤ 2^x)
    (hw : (w:ℝ) ≤ 2^x) (hd : (d:ℝ) ≤ 2^x)
    (hw' : W ≤ 2^y) (hb' : B ≤ 2^y) (ha : α ≤ (2:ℝ)^(-3*z))
    (hz : 4*y*((d+1:ℕ):ℝ) ≤ z) :
    0 ≤ (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((d:ℝ) * ((dim:ℝ) * W)^d * α)) ∧
    (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((d:ℝ) * ((dim:ℝ) * W)^d * α)) ≤
      (2:ℝ)^(-2*z) ∧
    (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((core:ℝ) * B)^d) ≤
      (2:ℝ)^(4*y*((d+1:ℕ):ℝ)) := by
  have ht : (0:ℝ) < 2 := by norm_num
  have mono : ∀ {a b : ℝ}, a ≤ b → (2:ℝ)^a ≤ 2^b :=
    fun h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hr : 1 + 2 / (2:ℝ)^bits ≤ (2:ℝ)^x := by
    have hp : 1 ≤ (2:ℝ)^bits := one_le_pow₀ (by norm_num)
    have hq : 2 / (2:ℝ)^bits ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    refine le_trans ?_ (mono (show (2:ℝ) ≤ x by linarith))
    rw [Real.rpow_two]
    linarith
  have hp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ 2^x → b ≤ 2^y →
      (a*b)^d ≤ (2:ℝ)^((x+y)*(d:ℝ)) := by
    intro a b ha₀ hb₀ ha₁ hb₁
    rw [Real.rpow_mul_natCast ht.le, Real.rpow_add ht]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul ha₁ hb₁ hb₀ (by positivity)) d
  have hxy := mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) d)
  have hyd : 0 ≤ y * (d:ℝ) := mul_nonneg (by linarith) (by positivity)
  push_cast at hz ⊢
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ (2:ℝ)^x * (2^x * (2^x * 2^((x+y)*(d:ℝ)) * 2^(-3*z))) := by
        have h := hp (Nat.cast_nonneg dim) hW hdim hw'
        exact mul_le_mul hw (mul_le_mul hr
          (mul_le_mul (mul_le_mul hd h (by positivity) (by positivity)) ha hα
            (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by
        simp only [← Real.rpow_add ht]
        apply mono
        linarith
  · calc
      _ ≤ (2:ℝ)^x * (2^x * 2^((x+y)*(d:ℝ))) := by
        have h := hp (Nat.cast_nonneg core) hB hcore hb'
        exact mul_le_mul hw (mul_le_mul hr h (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ ≤ _ := by
        simp only [← Real.rpow_add ht]
        apply mono
        linarith

end Q484.Scales

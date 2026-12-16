import Q484.Scales.Absorption

namespace Q484.Criterion
open Filter Q484.Scales

theorem discTensorScale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (c : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let P := precision a (m i) (D i)
      let bound := (m i : ℝ) * smoothR (m i)^c
      bound ≤ P ∧ ∀ n : ℕ, n + 1 ≤ U →
        2 * bound * ((n : ℝ) + 2) * (0 + (0 + 1 : ℝ) * (U^100 : ℕ) + 1) ≤ 29 * P := by
  have hp : 0 < 2*a := by positivity
  filter_upwards [h.absorb k 1 0 c hp, h.absorb k 1 (↑(101 : ℕ)) c hp] with i hb hu
  simp only [Real.rpow_zero, Real.rpow_natCast, one_mul] at hb hu
  let U := auxU k (m i)
  let W := (m i : ℝ) * smoothR (m i)^c
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have hb' : W ≤ precision a (m i) (D i) :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  refine ⟨hb', ?_⟩
  intro n hn
  have hn' : (n : ℝ) + 1 ≤ U := by exact_mod_cast (show n + 1 ≤ U from hn)
  have h1 : (1 : ℝ) ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (n : ℝ) + 2 ≤ 2 * U := by linarith
  have h3 : (U : ℝ)^100 + 1 ≤ 2 * (U : ℝ)^100 := by
    linarith only [one_le_pow₀ h1 (n := 100)]
  simp only [zero_add, one_mul, Nat.cast_pow]
  calc
    2 * W * ((n : ℝ) + 2) * ((U : ℝ)^100 + 1) ≤
        2 * W * (2 * U) * (2 * (U : ℝ)^100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
        (by positivity) (by positivity)
    _ = 8 * ((m i : ℝ) * ((U : ℝ)^101 * smoothR (m i)^c)) := by
      unfold W
      ring
    _ ≤ 8 * precision a (m i) (D i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
        (by norm_num)
    _ ≤ 29 * precision a (m i) (D i) :=
      mul_le_mul_of_nonneg_right (by norm_num) (hw.trans hb')

end Q484.Criterion

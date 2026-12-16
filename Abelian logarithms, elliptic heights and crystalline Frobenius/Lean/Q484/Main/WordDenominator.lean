import Q484.Smooth.IdealNorm
import Q484.Readout.DiscCover

namespace Q484.Main
open Q484.Smooth Q484.Readout Real NumberField
open scoped NumberField

theorem word_disc_cost {F : Type} [Field F] [NumberField F] (G : Ideal (𝓞 F)) :
    discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        normalizedLogNorm G / Real.log 2 := by
  rw [discCost, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    normalizedLogNorm, add_div, ← add_assoc, Real.logb, Real.logb, Real.logb]
  ring

set_option maxHeartbeats 1000000 in
theorem word_common_denominator {F : Type} [Field F] [NumberField F]
    {G J : Ideal (𝓞 F)} {n t bits q : ℕ} {x y height : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y)
    (hf : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ x)
    (hb : (bits : ℝ) ≤ x) (hj : normalizedLogNorm J ≤ x * Real.log 2)
    (hh : height ≤ y * Real.log 2)
    (hg : normalizedLogNorm G = 2 * (bits * Real.log 2) +
      (n : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J)) :
    discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ 3*x*(n+1 : ℝ) ∧
    Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
        2 * q + 4*x*(n+1 : ℝ)*(t+1 : ℝ) ∧
    Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (((n+2 : ℕ) : ℝ) * (2 * bits + height / Real.log 2)) ≤
        (q:ℝ) + 6*y*(n+1 : ℝ)*(t+1 : ℝ) := by
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := hx₀.trans hxy
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hnorm : normalizedLogNorm G / log 2 =
      2*(bits:ℝ) + n*(2*(bits:ℝ) + normalizedLogNorm J / log 2) := by
    rw [hg]
    field_simp
  have hd : discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ 3*x*(n+1 : ℝ) := by
    rw [word_disc_cost, hnorm]
    have h' := mul_le_mul_of_nonneg_left
      (show 2*(bits:ℝ) + normalizedLogNorm J / log 2 ≤ 3*x by
        linarith only [hb,(div_le_iff₀ hl).mpr hj]) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hf,hb,h']
  have hlog : Real.logb 2 3 ≤ 2 := by
    calc
      _ ≤ Real.logb 2 ((2:ℝ)^2) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  refine ⟨hd,?_,?_⟩
  · have h₁ : discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3 ≤
        4*x*(n+1 : ℝ) := by
      linarith only [hd,hlog,hx,mul_nonneg hx₀ (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [hf,hx₀,mul_nonneg hx₀ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) t)]
  · have h₁ : ((n+2 : ℕ) : ℝ) * (2 * bits + height / log 2) ≤ 6*y*(n+1 : ℝ) := by
      have h₂ : 2*(bits:ℝ) + height / log 2 ≤ 3*y := by
        linarith only [hb,hxy,(div_le_iff₀ hl).mpr hh]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (n+2))
      push_cast at h₃ ⊢
      linarith only [h₃,mul_nonneg hy₀ (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [hf,hxy,hy₀,mul_nonneg hy₀ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) t)]

end Q484.Main

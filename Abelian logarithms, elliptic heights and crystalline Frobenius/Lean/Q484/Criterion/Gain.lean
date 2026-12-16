import Q484.Tensor.ResiduePower

namespace Q484.Criterion
open NumberField Module

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Exact normalized gain for a selected set over one rational prime.
The sum of local degrees is in the form of Tensor.finite_ef_weight. -/
theorem prime_gain (s : Finset (Ideal (𝓞 F))) (n : ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (hover : ∀ v ∈ s, v.LiesOver (Ideal.span {(p : ℤ)})) :
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v * n : ℕ) : ℝ) *
      Real.logb 2 (Ideal.absNorm v : ℝ)) / (finrank ℚ F : ℝ) =
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ F : ℝ)) *
      (n * Real.logb 2 p) := by
  rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  letI := hs v hv
  letI := hover v hv
  rw [Q484.Tensor.residue_absNorm (p := p) v, Nat.cast_pow, Real.logb,
    Real.log_pow, Real.logb]
  push_cast
  ring

/-- Taking the floor loses at most log₂ p per unit of local degree weight. -/
theorem prime_gain_floor (s : Finset (Ideal (𝓞 F))) (P : ℝ)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (hover : ∀ v ∈ s, v.LiesOver (Ideal.span {(p : ℤ)})) :
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ F : ℝ)) *
      (P / 3 - Real.logb 2 p) ≤
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      ⌊P / (3 * Real.logb 2 p)⌋₊ : ℕ) : ℝ) *
      Real.logb 2 (Ideal.absNorm v : ℝ)) / (finrank ℚ F : ℝ) := by
  rw [prime_gain s _ hs hover]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => by positivity)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : 0 < Real.logb 2 p :=
    div_pos (Real.log_pos hp) (Real.log_pos (by norm_num))
  have h := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hlog)).mp
    (Nat.lt_floor_add_one (P / (3 * Real.logb 2 p)))
  linarith only [h]

theorem prime_gain_cut (s : Finset (Ideal (𝓞 F))) (P : ℝ)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (hover : ∀ v ∈ s, v.LiesOver (Ideal.span {(p : ℤ)})) :
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ F : ℝ)) *
      (P - Real.logb 2 p) ≤
    (∑ v ∈ s, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      ⌊P / Real.logb 2 p⌋₊ : ℕ) : ℝ) *
      Real.logb 2 (Ideal.absNorm v : ℝ)) / (finrank ℚ F : ℝ) := by
  simpa only [mul_div_cancel_left₀ P (by norm_num : (3 : ℝ) ≠ 0),
    mul_div_mul_left P (Real.logb 2 p) (by norm_num : (3 : ℝ) ≠ 0)] using
    prime_gain_floor s (3 * P) hs hover

end Q484.Criterion


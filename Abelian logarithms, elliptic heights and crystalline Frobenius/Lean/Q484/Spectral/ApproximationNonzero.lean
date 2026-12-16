import Mathlib

namespace Q484.Spectral

theorem approximation_nonzero {ι : Type*} {Y V : ι → ℂ} {N h : ℕ} {rate : ℝ}
    (hy : Y ≠ 0) (ht : ∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1)
    (he : ∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
      (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N)))
    (hr : 2 ≤ rate * N) : V ≠ 0 := by
  intro hv
  apply hy
  funext z
  change Y z = 0
  obtain ⟨p,a,hz,ha⟩ := he z
  have hsmall : |(a : ℝ) / 2 ^ h| < 1 := by
    refine ha.trans_lt ?_
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by linarith : -(rate * N) < 0)
  have hbig : (4:ℝ) ≤ 2 ^ ⌈rate * N⌉₊ := by
    have hn : 2 ≤ ⌈rate * N⌉₊ := by exact_mod_cast hr.trans (Nat.le_ceil _)
    exact le_trans (by norm_num : (4:ℝ) ≤ 2 ^ (2:ℕ))
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
  rw [hv, Pi.zero_apply, zero_add] at hz
  have hz' := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.ofReal_re] at hz'
  obtain ⟨hm,hp⟩ := abs_lt.mp hsmall
  have hgap : (2:ℝ) ^ ⌈rate * N⌉₊ * (p : ℝ) ≤ -4 ∨
      (2:ℝ) ^ ⌈rate * N⌉₊ * (p : ℝ) = 0 ∨
      4 ≤ (2:ℝ) ^ ⌈rate * N⌉₊ * (p : ℝ) := by
    rcases lt_trichotomy p 0 with hneg | hzero | hpos
    · left
      have hle : (p : ℝ) ≤ -1 := by exact_mod_cast (show p ≤ -1 by omega)
      linarith only [hbig, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2:ℝ)^⌈rate*N⌉₊)]
    · exact Or.inr (Or.inl (by simp [hzero]))
    · right; right
      have hle : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      linarith only [hbig, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2:ℝ)^⌈rate*N⌉₊)]
  rcases ht z with h0 | h1 | h1
  · exact h0
  · rw [h1, Complex.one_re] at hz'
    rcases hgap with h | h | h <;> linarith
  · rw [h1, Complex.neg_re, Complex.one_re] at hz'
    rcases hgap with h | h | h <;> linarith

end Q484.Spectral

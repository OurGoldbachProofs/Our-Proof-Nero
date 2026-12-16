import Mathlib

namespace Q484.Local

variable {A : Type*} [AddCommGroup A]

/-- Finite telescoping at doubling, before division by 4^m. -/
theorem height_doubling_error (h : A → ℝ) (C : ℝ)
    (h2 : ∀ P, |h ((2 : ℕ) • P) - 4 * h P| ≤ C) (P : A) (m : ℕ) :
    |h ((2 ^ m : ℕ) • P) - 4 ^ m * h P| ≤ (4 ^ m - 1) * C / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (2 : ℕ), mul_smul, pow_succ' (4 : ℝ)]
    have hs := abs_le.mp (h2 ((2 ^ m : ℕ) • P))
    have hi := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> linarith

/-- The fixed-multiplier height errors need no uniformity in n. The
zero multiplier is included by taking C 0 = h 0 for a nonnegative height. -/
theorem division_height (h : A → ℝ) (hn : ∀ P, 0 ≤ h P) (C : ℕ → ℝ)
    (herr : ∀ n : ℕ, ∀ P, |h (n • P) - (n : ℝ)^2 * h P| ≤ C n)
    {Y R : A} {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) (he : N • Y = j • R) :
    h Y ≤ h R + 2 * C 2 / 3 + 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C N + C j) (by norm_num : (1 : ℝ) < 4)
  have h2 : ∀ P, |h ((2 : ℕ) • P) - 4 * h P| ≤ C 2 := by
    intro P
    have hp := herr 2 P
    norm_num at hp
    exact hp
  have hc : 0 ≤ C 2 := (abs_nonneg _).trans (h2 Y)
  have hmul : N • ((2 ^ m : ℕ) • Y) = j • ((2 ^ m : ℕ) • R) := by
    rw [smul_comm N, he, smul_comm j]
  have hleft := (abs_le.mp (herr N ((2 ^ m : ℕ) • Y))).1
  rw [hmul] at hleft
  have hright := (abs_le.mp (herr j ((2 ^ m : ℕ) • R))).2
  have hsq : (j : ℝ)^2 ≤ (N : ℝ)^2 := by gcongr
  have hcomp := mul_le_mul_of_nonneg_right hsq (hn ((2 ^ m : ℕ) • R))
  have hscaled : (N : ℝ)^2 * (h ((2 ^ m : ℕ) • Y) - h ((2 ^ m : ℕ) • R)) ≤ 4^m := by
    linarith
  have hone : 1 ≤ (N : ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from hN))
  have hdiff : h ((2 ^ m : ℕ) • Y) - h ((2 ^ m : ℕ) • R) ≤ 4^m := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hone)
    exact hscaled.trans (le_mul_of_one_le_left (by positivity) hone)
  have hy := (abs_le.mp (height_doubling_error h (C 2) h2 Y m)).1
  have hr := (abs_le.mp (height_doubling_error h (C 2) h2 R m)).2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4 : ℝ)^m)
  linarith

end Q484.Local

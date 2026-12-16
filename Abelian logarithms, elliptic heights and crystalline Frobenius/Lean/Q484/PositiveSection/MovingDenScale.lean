import Mathlib

namespace Q484.PositiveSection

theorem movingDenScale (S K : ℝ) (g c t : ℕ) (hs : 1 ≤ S) (hk : 16 ≤ K)
    (hlog : Real.log S ≤ K) (hg : (g : ℝ) ≤ Real.exp (S*K))
    (hc : (c : ℝ) ≤ Real.exp K) (ht : (t : ℝ) ≤ S*K) :
    Real.log ((g * (c^t * t.factorial) : ℕ) : ℝ) ≤ S*K^5 := by
  have hS : 0 < S := by linarith
  have hK : 0 < K := by linarith
  by_cases hz : g * (c^t * t.factorial) = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  have hp : 0 < ((g * (c^t * t.factorial) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hz
  rw [Real.log_le_iff_le_exp hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  have ht' : (t : ℝ) ≤ Real.exp (K + K) := by
    rw [Real.exp_add]
    exact ht.trans (mul_le_mul ((Real.log_le_iff_le_exp hS).mp hlog)
      (by linarith [Real.add_one_le_exp K]) hK.le (Real.exp_pos _).le)
  have hf : (t.factorial : ℝ) ≤ (t : ℝ)^t := by
    exact_mod_cast Nat.factorial_le_pow t
  calc
    _ ≤ Real.exp (S*K) * (Real.exp K ^ t * Real.exp (K+K) ^ t) := by
      exact mul_le_mul hg (mul_le_mul (pow_le_pow_left₀ (by positivity) hc t)
        (hf.trans (pow_le_pow_left₀ (by positivity) ht' t)) (by positivity)
        (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (S*K + (t*K + t*(K+K))) := by
      rw [Real.exp_add (S*K), Real.exp_add ((t : ℝ)*K), Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ Real.exp (S*K^5) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ S*K + (S*K*K + S*K*(K+K)) := by gcongr <;> exact ht
        _ = S*(K+3*K^2) := by ring
        _ ≤ S*K^3 := by
          apply mul_le_mul_of_nonneg_left _ hS.le
          nlinarith [mul_nonneg (show 0 ≤ K-4 by linarith) (sq_nonneg K)]
        _ ≤ S*K^5 := by
          apply mul_le_mul_of_nonneg_left _ hS.le
          exact pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 3 ≤ 5)

end Q484.PositiveSection

#print axioms Q484.PositiveSection.movingDenScale

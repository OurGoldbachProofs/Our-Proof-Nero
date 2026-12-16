import Mathlib

namespace Q484.PositiveSection
set_option Elab.async false

theorem movingMScale (S K : ℝ) (D v A σ J Y t : ℕ) (b : ℝ)
    (hs : 1 ≤ S) (hk : 16 ≤ K) (hd : (D:ℝ) ≤ K) (hv : (v:ℝ) ≤ K)
    (ha : (A:ℝ) ≤ Real.exp K) (hσ : (σ:ℝ) ≤ Real.exp K)
    (hb : 1 ≤ b) (hbu : b ≤ Real.exp K) (hj : 1+(J:ℝ) ≤ Real.exp K)
    (hy : (Y:ℝ) ≤ K) (ht : (t:ℝ) ≤ S*K) :
    (1 + ((D:ℝ)+1)^v * ((A:ℝ) * (σ:ℝ) * b * (1 + J : ℝ)^Y)) ^ t ≤
      Real.exp (S*K^6) := by
  have hK : 1 ≤ K := by linarith
  have hD : (D:ℝ) + 1 ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hprod : ((D:ℝ)+1)^v * ((A:ℝ) * (σ:ℝ) * b * (1 + J : ℝ)^Y) ≤
      Real.exp (2*K^2 + 3*K) := by
    calc
      _ ≤ (Real.exp K)^v * (Real.exp K * Real.exp K * Real.exp K * (Real.exp K)^Y) := by
        gcongr
      _ ≤ Real.exp (2*K^2 + 3*K) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right hv (zero_le_one.trans hK),
          mul_le_mul_of_nonneg_right hy (zero_le_one.trans hK)]
  have hbase : 1 + ((D:ℝ)+1)^v * ((A:ℝ) * (σ:ℝ) * b * (1 + J : ℝ)^Y) ≤
      Real.exp (K^5) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (2*K^2 + 3*K) := by
        have hh := Real.add_one_le_exp (2*K^2 + 3*K)
        nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1)
          (Real.exp_pos (2*K^2 + 3*K)).le]
      _ ≤ Real.exp (K^5) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        refine le_trans ?_ (pow_le_pow_right₀ hK (show 3 ≤ (5 : ℕ) by decide))
        nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  calc
    _ ≤ (Real.exp (K^5))^t := pow_le_pow_left₀ (by positivity) hbase t
    _ ≤ Real.exp (S*K^6) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ K^5)).trans_eq (by ring)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingMScale

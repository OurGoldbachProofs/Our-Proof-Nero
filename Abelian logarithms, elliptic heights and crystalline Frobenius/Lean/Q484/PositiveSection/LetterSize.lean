import Mathlib

namespace Q484.PositiveSection

theorem letterSize (n : ℕ) {M : ℕ} {B₀ eta P Q₀ mass r : ℝ}
    (hB : 0 ≤ B₀) (he : 0 < eta) (hP : 0 ≤ P) (hQ : 1 ≤ Q₀)
    (hb : B₀ ≤ Real.exp M) (heta : 1 + eta⁻¹ ≤ Real.exp M)
    (hp : P ≤ Real.exp M) (hm : mass ≤ M) (hr : r ≤ M) :
    (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass * Real.exp r ≤
      Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M) := by
  have hq : 0 < Q₀ := lt_of_lt_of_le zero_lt_one hQ
  have hpow : Q₀ ^ M = Real.exp ((M : ℝ) * Real.log Q₀) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
  calc
    _ ≤ (Real.exp M * (Real.exp M * Real.exp M * Q₀^M)) ^ (n+1) *
        Real.exp M * Real.exp M := by
          have h1 := Real.exp_le_exp.mpr hm
          have h2 := Real.exp_le_exp.mpr hr
          gcongr
    _ = _ := by
      rw [hpow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem letterSize_inputs {M t : ℕ} {B₀ eta : ℝ}
    (he : 0 < eta) (he1 : eta ≤ 1)
    (hb : B₀ * eta⁻¹ ≤ (2 : ℝ) ^ (4*t))
    (hi : eta⁻¹ ≤ (2 : ℝ) ^ t) (hM : 8 * (4*t+1) ≤ M) :
    B₀ ≤ Real.exp M ∧ 1 + eta⁻¹ ≤ Real.exp M := by
  have hpow (k : ℕ) (hk : k ≤ M) : (2 : ℝ)^k ≤ Real.exp M := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ (Real.exp 1)^k := by gcongr
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (by exact_mod_cast hk)
  constructor
  · calc
      B₀ = B₀ * eta⁻¹ * eta := by rw [mul_assoc, inv_mul_cancel₀ he.ne', mul_one]
      _ ≤ (2 : ℝ)^(4*t) * 1 := mul_le_mul hb he1 he.le (by positivity)
      _ ≤ Real.exp M := by rw [mul_one]; exact hpow (4*t) (by omega)
  · have hone : (1 : ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    refine le_trans ?_ (hpow (t+1) (by omega))
    rw [pow_succ]
    linarith

end Q484.PositiveSection

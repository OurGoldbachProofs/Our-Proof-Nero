import Mathlib

namespace Q484.Criterion

/-- The dimensions used at line 521 satisfy both lower cutoffs of the
compressed model. R is the twentieth power of the scale parameter. -/
theorem compression_cutoffs (N R : ℝ) (hR : 2 ≤ R) (hN : 2 * R ≤ N)
    (H multiplicity : ℕ) (hH : 1 ≤ H) (hm : 1 ≤ multiplicity) :
    let bits := ⌊Real.logb 2 (N / R)⌋₊
    1 ≤ multiplicity * bits ∧ 2 ≤ H * ⌊N / (2 : ℝ)^bits⌋₊ ^ multiplicity := by
  intro bits
  have hr : 0 < R := by linarith
  have hdiv : 2 ≤ N / R := (le_div_iff₀ hr).mpr hN
  have hlog : 1 ≤ Real.logb 2 (N / R) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hdiv
  have hb : 1 ≤ bits := Nat.le_floor (by simpa using hlog)
  have hpow : (2 : ℝ)^bits ≤ N / R := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.floor_le (zero_le_one.trans hlog))
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) (by linarith : 0 < N / R)] at h
    exact h
  have htwo : 2 ≤ ⌊N / (2 : ℝ)^bits⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity : 0 < (2 : ℝ)^bits)]
    exact (mul_le_mul_of_nonneg_right hR (by positivity)).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hr).mp hpow)
  refine ⟨Nat.mul_pos hm hb, ?_⟩
  have h := Nat.pow_le_pow_right (by omega : 0 < ⌊N / (2 : ℝ)^bits⌋₊) hm
  rw [pow_one] at h
  exact (htwo.trans h).trans (by simpa using Nat.mul_le_mul_right (⌊N / (2 : ℝ)^bits⌋₊ ^ multiplicity) hH)

end Q484.Criterion

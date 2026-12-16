import Q484.Scales.CriterionErrors

namespace Q484.Criterion

/-- The ordinary logarithmic budget controls rows, paths, degree and
digit alphabet. The potentially larger entry heights only cost digit bits. -/
theorem receivingPrecision {digits degree roundBits u h w : ℕ}
    {rows pathCount entryBound : ℝ}
    (hr : 0 ≤ rows) (hp : 0 ≤ pathCount) (he : 0 ≤ entryBound)
    (hd : 1 ≤ degree)
    (hrows : rows ≤ (2 : ℝ)^u) (hpaths : pathCount ≤ (2 : ℝ)^u)
    (hdegree : (degree : ℝ) ≤ (2 : ℝ)^u)
    (halphabet : 2 * (2 * (digits : ℝ) + 1) ≤ (2 : ℝ)^u)
    (hentry : entryBound ≤ (2 : ℝ)^h)
    (hround : u + (u + u * degree) + w + 2 ≤ roundBits)
    (hdigits : roundBits + h * degree + 1 ≤ digits) :
    roundBits ≤ digits * degree ∧
    rows * (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree))) +
      rows * (2 * (pathCount * (2 * (2 * (digits : ℝ) + 1))^degree) / (2 : ℝ)^roundBits)
      ≤ 1 / (2 : ℝ)^w := by
  have hmass : pathCount * (2 * (2 * (digits : ℝ) + 1))^degree ≤
      (2 : ℝ)^(u + u * degree) := by
    rw [pow_add, pow_mul]
    exact mul_le_mul hpaths (pow_le_pow_left₀ (by positivity) halphabet degree)
      (by positivity) (by positivity)
  refine ⟨le_trans (by omega : roundBits ≤ digits) (Nat.le_mul_of_pos_right digits hd),
    Q484.Scales.criterion_paired_tail hr hrows hmass ?_ hround⟩
  have hu : u ≤ u * degree := Nat.le_mul_of_pos_right u hd
  have hsum : u + u + u + h * degree + 2 + (w+1) ≤ digits := by omega
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul hrows hpaths hp (by positivity))
    hdegree (by positivity) (by positivity)) (pow_le_pow_left₀ he hentry degree)
      (by positivity) (by positivity)
  calc
    _ = (rows * pathCount * (degree : ℝ) * entryBound^degree * 2^2) /
        (2 : ℝ)^digits := by ring
    _ ≤ 1 / (2 : ℝ)^(w+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 2^2))
        (by positivity : (0 : ℝ) ≤ 2^(w+1))).trans ?_
      simpa only [pow_add, pow_mul] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsum)

end Q484.Criterion

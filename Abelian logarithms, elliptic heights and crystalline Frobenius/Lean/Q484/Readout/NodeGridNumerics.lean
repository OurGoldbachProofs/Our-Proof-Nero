import Q484.Scales.Paper

namespace Q484.Readout
open Filter Q484.Scales

theorem nodeGridNumerics {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
    {a : ℝ} (_ha : 0 < a) (e : ℕ) :
    ∀ᶠ i in atTop, (seq i : ℝ)^e ≤ (2 : ℝ)^((seq i)^2) ∧
      ((2 : ℝ)^((seq i)^4))⁻¹ ≤ (2 : ℝ)^(-4 * precision a (seq i) (deg i)) / 2 := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop e),
    h.m_top.eventually (eventually_ge_atTop 3),
    (h.D_m (2*a) zero_lt_one).def zero_lt_one] with i he hm hd
  constructor
  · have hh : (seq i : ℝ) ≤ (2 : ℝ)^(seq i) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := seq i)).le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh e).trans ?_
    rw [← pow_mul, sq (seq i)]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left _ he)
  · have hD : (deg i : ℝ) ^ (2*a) ≤ (seq i : ℝ) := by
      simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ (deg i : ℝ) ^ (2*a))] using hd
    have hp : precision a (seq i) (deg i) ≤ (seq i : ℝ)^2 := by
      rw [precision, sq]
      exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
    have hm' : (3 : ℝ) ≤ seq i := by exact_mod_cast hm
    have hsq : (9 : ℝ) ≤ (seq i : ℝ)^2 := by nlinarith
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    nlinarith [sq_nonneg ((seq i : ℝ)^2 - 5)]

end Q484.Readout

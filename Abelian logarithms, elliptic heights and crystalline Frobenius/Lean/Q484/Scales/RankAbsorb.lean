import Q484.Scales.TensorScale

namespace Q484.Scales

open Filter

theorem PaperScale.rank_absorb {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (_hk : 0 < k) (A c : ℝ) :
    ∀ᶠ i in atTop, ∀ ρ dim : ℝ, 0 ≤ ρ → 0 ≤ dim →
      ρ * smoothR (m i) ^ 30 ≤ dim * A * (auxU k (m i) : ℝ) ^ c →
      4 * smoothR (m i) * gridZ (m i) * ρ ≤ dim := by
  have ht := smooth_top.comp h.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop A),
    (h.U_R k c (show (0 : ℝ) < 1 by norm_num)).def one_pos] with i h4 hA hu
  intro ρ dim _hρ hd he
  let R := smoothR (m i)
  have hp : 0 < R := smoothR_pos _
  change 4 ≤ R at h4
  change A ≤ R at hA
  have h1 : 1 ≤ R := by linarith
  have hz : gridZ (m i) ≤ R := by
    unfold gridZ
    exact (Real.rpow_le_rpow_of_exponent_le h1
      (show (1/4 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one R)
  have hz0 : 0 ≤ gridZ (m i) := Real.rpow_nonneg hp.le _
  have hu0 : 0 ≤ (auxU k (m i) : ℝ) ^ c := by positivity
  have hu1 : (auxU k (m i) : ℝ) ^ c ≤ R := by
    simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul, abs_of_nonneg hu0,
      abs_of_nonneg (smoothR_pos (m i)).le] using hu
  have hcoeff : 4 * R * gridZ (m i) * (A * (auxU k (m i) : ℝ) ^ c) ≤ R ^ 30 := by
    calc
      _ ≤ 4 * R * gridZ (m i) * (R * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hu1 hu0 hp.le) (by positivity)
      _ ≤ R * R * R * (R * R) := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right h4 hp.le) hz hz0 (by positivity))
        (by positivity)
      _ = R ^ 5 := by ring
      _ ≤ R ^ 30 := pow_le_pow_right₀ h1 (by decide)
  apply le_of_mul_le_mul_right _ (pow_pos hp 30)
  calc
    _ = 4 * R * gridZ (m i) * (ρ * R ^ 30) := mul_assoc _ _ _
    _ ≤ 4 * R * gridZ (m i) * (dim * A * (auxU k (m i) : ℝ) ^ c) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = dim * (4 * R * gridZ (m i) * (A * (auxU k (m i) : ℝ) ^ c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff hd

end Q484.Scales

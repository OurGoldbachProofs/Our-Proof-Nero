import Q484.Scales.Paper

namespace Q484.Stopping
open Filter Q484.Scales

theorem target_card_exp_nat {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop, ∀ n : ℕ, (n : ℝ) ≤ X (m i) ^ (7*k) →
      m i ^ n ≤ (2 : ℕ) ^ (auxU k (m i) / 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  filter_upwards [scale.m_top.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (4 * Real.log 2))] with i hm hl
  intro n hn
  have hx : 4 ≤ X (m i) := (le_div_iff₀ h2).mpr hl
  have hx1 : 1 ≤ X (m i) := by linarith
  have hx0 : 0 ≤ X (m i) := by linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (auxU k (m i) / 2), ← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
    (show (0 : ℝ) < m i by positivity), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hu : (4 : ℝ) ≤ auxU k (m i) := by
    calc
      _ ≤ X (m i) ^ 1 := by simpa using hx
      _ ≤ X (m i) ^ (10*k) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ _ := Nat.le_ceil _
  have hb : X (m i) * n * 4 ≤ (auxU k (m i) : ℝ) := by
    calc
      _ ≤ X (m i) * X (m i) ^ (7*k) * X (m i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hx0) hx (by norm_num) (by positivity)
      _ = X (m i) ^ (7*k+2) := by rw [pow_add]; ring
      _ ≤ X (m i) ^ (10*k) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ _ := Nat.le_ceil _
  have hd : auxU k (m i) ≤ 2 * (auxU k (m i) / 2) + 1 := by omega
  have hd' : (auxU k (m i) : ℝ) ≤ 2 * ((auxU k (m i) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hd
  change X (m i) * n ≤ ((auxU k (m i) / 2 : ℕ) : ℝ)
  linarith

end Q484.Stopping

import Q484.Scales.CoordinateRank
import Q484.Scales.Dyadic

namespace Q484.Scales
open Filter

private theorem grow_grid_power {u c : ℝ} {a b : ℕ}
    (hu : 1 ≤ u) (hc : c ≤ u) (hab : a + 1 ≤ b) : c*u^a ≤ u^b := by
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hu) a)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ hu hab)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem coordinate_saving {H m N s : ℕ} {u D : ℝ}
    (hu : 1024 ≤ u) (hm : 0 < m) (hd : H * (N:ℝ)^m ≤ D)
    (hD : u^600 ≤ D) (hn : 16*u^600*2^s ≤ N) :
    (coordinateRank H m N s (u^801) (D/u^10000) : ℝ) ≤ D/(2*u^500) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hp : 0 < D := (pow_pos hu0 600).trans_le hD
  have he : 4*(u^801)^3*u^600 ≤ u^10000 := by
    rw [mul_assoc, ← pow_mul u 801 3, ← pow_add u (801*3) 600]
    exact grow_grid_power hu1 (by linarith) (by decide)
  have hr : 4*(u^801)^3*u^600*(D/u^10000) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm D]
    exact mul_le_mul_of_nonneg_right he hp.le
  have hc := coordinateRank_small hm (pow_pos hu0 600) (one_le_pow₀ (one_le_pow₀ hu1))
    (grow_grid_power hu1 (by linarith) (by decide : 600+1 ≤ 801)) hn hd
    (by positivity) hr
  have h1 := (one_le_div (pow_pos hu0 600)).mpr hD
  calc
    _ ≤ (⌈D/u^600⌉₊ : ℝ) := Nat.cast_le.mpr hc
    _ ≤ D/u^600 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 2 * (D/u^600) := by linarith
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = D * (4*u^500) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (grow_grid_power hu1 (by linarith) (by decide)) hp.le

theorem PaperScale.coordinate_dyadic_saving {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, 16*(auxU k (m i):ℝ)^600*2^gridS k (m i) ≤ (m i:ℝ)^k := by
  have he := (h.U_R k ((600:ℕ):ℝ) (show (0:ℝ) < 1/4 by norm_num)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h.grid_dyadic hk, he] with i hi hi'
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 600),
    abs_of_nonneg (Real.rpow_nonneg hp.le (1/4:ℝ))] at hi'
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 16)) (by positivity)) hi.1

end Q484.Scales

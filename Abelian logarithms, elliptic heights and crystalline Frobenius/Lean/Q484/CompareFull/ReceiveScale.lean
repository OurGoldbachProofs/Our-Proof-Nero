import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

namespace Q484.CompareFull
open Q484.Scales Q484.MovingCompare Filter
set_option maxHeartbeats 2000000

private theorem receiveSize (B vcount degree : ℕ) {m R A : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 2^R) (hr : 1 ≤ R)
    (hc : (vcount:ℝ)+1+B*(vcount:ℝ) ≤ R) (hd : (degree:ℝ) ≤ A) :
    ((degree:ℝ)+1)^vcount * ((2:ℝ)^A * ((m^B)^degree)^vcount) ≤
      (2:ℝ)^(A*R^2) := by
  have hA := (Nat.cast_nonneg (α := ℝ) degree).trans hd
  have hR := zero_le_one.trans hr
  have h2 : (0:ℝ) < 2 := by norm_num
  have hdeg : (degree:ℝ)+1 ≤ (2:ℝ)^(degree:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show degree+1 ≤ 2^degree from Nat.lt_two_pow_self)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hdeg vcount)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hm hm' B) degree) vcount)
      (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ A*vcount + (A + R*B*A*vcount) := by gcongr
    _ ≤ (A*R)*((vcount:ℝ)+1+B*(vcount:ℝ)) := by
      have ha : A ≤ A*R := le_mul_of_one_le_right hA hr
      linarith only [ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) vcount)]
    _ ≤ (A*R)*R := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem receiveScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (B vcount : ℕ)
    {b₀ z : ℝ} (hb₀ : 43 ≤ b₀) (hz : b₀+5 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let P := (m:ℝ)*(deg i:ℝ)^(2*exponent d k)
    ∀ degree : ℕ, degree ≤ ⌊P*R^b₀⌋₊ →
      ((degree:ℝ)+1)^vcount * ((2:ℝ)^(P*R^b₀) * (((m:ℝ)^B)^degree)^vcount) ≤
        (2:ℝ)^(P*R^(z-1)) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop ((vcount:ℝ)+1+B*(vcount:ℝ))),
    (scale.U_R 1 1 zero_lt_one).def zero_lt_one] with i hm hc hu
  intro m R P degree hdegree
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ R := le_trans (by
    linarith [Nat.cast_nonneg (α := ℝ) vcount, show (0:ℝ) ≤ B*(vcount:ℝ) by positivity] :
      (1:ℝ) ≤ (vcount:ℝ)+1+B*(vcount:ℝ)) hc
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hP : 0 ≤ P := by unfold P; positivity
  have hx : 1 ≤ X m := by
    unfold X Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hm2
  have hU : (auxU 1 m:ℝ) ≤ R := by
    change ‖(auxU 1 m:ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos hR] using hu
  have hm' : (m:ℝ) ≤ 2^R := by
    have hX : X m ≤ R :=
      (show X m ≤ X m^(10*1:ℕ) by
        simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 10*1)).trans
        ((Nat.le_ceil _).trans hU)
    exact (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
      (by linarith : (0:ℝ) < m)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hX)
  have hd : (degree:ℝ) ≤ P*R^b₀ :=
    (Nat.cast_le.mpr hdegree).trans (Nat.floor_le (by positivity))
  refine (receiveSize B vcount degree (Nat.cast_nonneg m) hm' hr hc hd).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by
    norm_num; linarith)) hP

#print axioms receiveScale
end Q484.CompareFull

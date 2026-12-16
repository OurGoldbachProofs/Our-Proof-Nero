import Mathlib

namespace Q484.PositiveSection

private theorem movingExpPower {x a K : ℝ} {v : ℕ} (hx : 0 ≤ x)
    (h : x ≤ Real.exp a) (ha : 0 ≤ a) (hv : (v : ℝ) ≤ K) :
    x^v ≤ Real.exp (K*a) := by
  refine (pow_le_pow_left₀ hx h v).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv ha)

set_option maxHeartbeats 1500000 in
theorem movingMassScale (S K : ℝ) (X Y degree v n : ℕ) (B : ℝ)
    (hs : 1 ≤ S) (hk : 16 ≤ K) (hx : (X:ℝ) ≤ Real.exp (S*K))
    (hy : (Y:ℝ) ≤ K) (hd : (degree:ℝ) ≤ S*K) (hv : (v:ℝ) ≤ K) (hn : (n:ℝ) ≤ K)
    (hb : 1 ≤ B) (hbu : B ≤ Real.exp (S*K^8)) :
    let mass := max 1 (X : ℝ) * (((Y * degree : ℕ) : ℝ) + 1)^v *
      max B ((((degree:ℝ)+1)^v * B)^Y)
    let deg := n * (Y * degree)
    ((deg:ℝ)+1)^v * mass^n ≤ (2:ℝ) ^ (S*K^18) := by
  intro mass deg
  have hk1 : 1 ≤ K := by linarith
  have hk0 := zero_le_one.trans hk1
  have hs0 := zero_le_one.trans hs
  have hb0 := zero_le_one.trans hb
  let H := S*K^8
  have hH : 0 ≤ H := by unfold H; positivity
  have hsk : S*K ≤ H := mul_le_mul_of_nonneg_left (le_self_pow₀ hk1 (by decide : (8:ℕ) ≠ 0)) hs0
  have hY : ((Y * degree : ℕ):ℝ) ≤ K*(S*K) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hy hd (by positivity) hk0
  have hY' : ((Y * degree : ℕ):ℝ) ≤ H := by
    refine hY.trans ?_
    rw [show K*(S*K) = S*K^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by decide : (2:ℕ) ≤ 8)) hs0
  have hdeg : (deg:ℝ) ≤ H := by
    unfold deg
    rw [Nat.cast_mul]
    refine (mul_le_mul hn hY (by positivity) hk0).trans ?_
    rw [show K*(K*(S*K)) = S*K^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by decide : (3:ℕ) ≤ 8)) hs0
  have hp (t : ℕ) (ht : (t:ℝ) ≤ H) : ((t:ℝ)+1)^v ≤ Real.exp (K*H) :=
    movingExpPower (by positivity)
      ((add_le_add ht le_rfl).trans (Real.add_one_le_exp H)) hH hv
  have hx' : max 1 (X:ℝ) ≤ Real.exp H :=
    max_le (Real.one_le_exp hH) (hx.trans (Real.exp_le_exp.mpr hsk))
  have hbase : ((degree:ℝ)+1)^v * B ≤ Real.exp (K*H+H) := by
    rw [Real.exp_add]
    exact mul_le_mul (hp degree (hd.trans hsk)) hbu hb0 (Real.exp_pos _).le
  have hmax : max B ((((degree:ℝ)+1)^v * B)^Y) ≤ Real.exp (K*(K*H+H)) := by
    refine max_le (hbu.trans (Real.exp_le_exp.mpr ?_))
      (movingExpPower (by positivity) hbase (by positivity) hy)
    exact (le_add_of_nonneg_left (mul_nonneg hk0 hH)).trans
      (le_mul_of_one_le_left (by positivity) hk1)
  have hm : mass ≤ Real.exp (H+K*H+K*(K*H+H)) := by
    rw [Real.exp_add, Real.exp_add H]
    exact mul_le_mul (mul_le_mul hx' (hp _ hY') (by positivity) (Real.exp_pos _).le)
      hmax (hb0.trans (le_max_left _ _)) (by positivity)
  have hm0 : 0 ≤ mass := by unfold mass; positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (hp _ hdeg) (movingExpPower hm0 hm (by positivity) hn)
    (pow_nonneg hm0 n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hk1 (by decide : (3:ℕ) ≠ 0)) hH
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 (by decide : (2:ℕ) ≤ 3)) hH
  calc
    _ ≤ 5 * (K^3 * H) := by linarith only [h₁,h₂]
    _ ≤ Real.log 2 * K^7 * (K^3 * H) := by
      have h7 : 16 ≤ K^7 := hk.trans (le_self_pow₀ hk1 (by decide : (7:ℕ) ≠ 0))
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (5:ℝ) ≤ 1/2*16).trans (mul_le_mul hl h7 (by norm_num) (by linarith)))
        (by positivity)
    _ = _ := by unfold H; ring

end Q484.PositiveSection

import Q484.Scales.Paper

namespace Q484.Tensor
open Filter Q484.Scales

private theorem capacity_power (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    (1+x)^k*x ≤ x^k*(x+3^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx0 := zero_le_one.trans hx
    have hc : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    calc
      _ = ((1+x)^k*x)*(1+x) := by rw [pow_succ]; ring
      _ ≤ (x^k*(x+3^k))*(1+x) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = x^k*((x+3^k)*(1+x)) := mul_assoc _ _ _
      _ ≤ x^k*(x*(x+3^(k+1))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right hx (zero_le_one.trans hc),
          mul_le_mul_of_nonneg_left hc hx0]
      _ = _ := by rw [pow_succ x, mul_assoc]

theorem capacityRest {seq deg : ℕ → ℕ} (h : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let L := ⌈(X (seq j))^3⌉₊
      (((1+L)^k-L^k : ℕ) : ℝ) * Real.log (seq j : ℝ) ≤
          ε * ((L^k : ℕ) : ℝ) * Real.log (deg j : ℝ) ∧
      Real.log (seq j : ℝ) ≤ ε * ((L^k : ℕ) : ℝ) * Real.log (deg j : ℝ) := by
  have hm : Tendsto (fun j => Real.log (seq j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)
  have hd : Tendsto (fun j => Real.log (deg j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.D_top)
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hd.eventually (eventually_ge_atTop ((3:ℝ)^k / ε))] with j hj hj'
  intro L
  have hlog : Real.log (seq j : ℝ) ≤ X (seq j) := by
    unfold X Real.logb
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    exact mul_le_of_le_one_right (zero_le_one.trans hj)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hL : Real.log (seq j : ℝ) ≤ (L:ℝ) := by
    have hcube : X (seq j) ≤ X (seq j)^3 := by
      simpa using pow_le_pow_right₀ (hj.trans hlog) (by decide : 1 ≤ 3)
    exact hlog.trans (hcube.trans (Nat.le_ceil _))
  have hL1 := hj.trans hL
  have hC : (3:ℝ)^k ≤ ε * Real.log (deg j : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hj'
  have hbound : (L:ℝ)^k * 3^k ≤ ε * ((L^k:ℕ):ℝ) * Real.log (deg j : ℝ) := by
    rw [Nat.cast_pow, mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)).trans (le_trans ?_ hbound)
    rw [Nat.cast_sub (Nat.pow_le_pow_left (show L ≤ 1 + L by omega) k)]
    push_cast
    linarith only [capacity_power (L:ℝ) hL1 k]
  · refine hL.trans (le_trans ?_ hbound)
    have hp : (L:ℝ) ≤ (L:ℝ)^k := by
      simpa using pow_le_pow_right₀ hL1 (show 1 ≤ k by omega)
    exact hp.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end Q484.Tensor

import Q484.Scales.Paper

namespace Q484.Stopping
open Filter Q484.Scales

private theorem rest_power (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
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

theorem node_rest {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (_hk : 2 ≤ k) (c : ℕ) :
    ∀ᶠ i in atTop, let B := ⌈(X (m i))^3⌉₊
      c*((1+B)^k-B^k) ≤ (1+B)^k := by
  have hm : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop ((c:ℝ)*3^k))] with i hi hc
  intro B
  have hlog : Real.log (m i : ℝ) ≤ X (m i) := by
    unfold X Real.logb
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    exact mul_le_of_le_one_right (zero_le_one.trans hi)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hB : Real.log (m i : ℝ) ≤ (B:ℝ) := by
    have hcube : X (m i) ≤ X (m i)^3 := by
      simpa using pow_le_pow_right₀ (hi.trans hlog) (by decide : 1 ≤ 3)
    exact hlog.trans (hcube.trans (Nat.le_ceil _))
  have hp := Nat.pow_le_pow_left (show B ≤ 1 + B by omega) k
  refine le_trans ?_ hp
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_sub hp]
  push_cast
  have h1 := hi.trans hB
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h1)
  linarith only [mul_le_mul_of_nonneg_left (rest_power (B:ℝ) h1 k) (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left (hc.trans hB) (pow_nonneg (zero_le_one.trans h1) k)]

end Q484.Stopping

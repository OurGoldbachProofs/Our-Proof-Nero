import Mathlib

namespace Q484.MovingCompare

private theorem padRatioAux {d q w : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : q*w*2 ≤ d) (n : ℕ) (hn : (n:ℝ) ≤ w) :
    (d+q)^n*w ≤ d^n*(w+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h' : (n:ℝ) ≤ w := by linarith
    have hs : (w+n)*q ≤ d := by
      nlinarith [mul_le_mul_of_nonneg_right h' hq]
    calc
      _ = ((d+q)^n*w)*(d+q) := by rw [pow_succ]; ring
      _ ≤ (d^n*(w+n))*(d+q) := mul_le_mul_of_nonneg_right (ih h') (by positivity)
      _ = d^n*((w+n)*d+(w+n)*q) := by ring
      _ ≤ d^n*((w+n)*d+d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem padRatio {d Q f X Y : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (h : (Q:ℝ)*f*2*R^30 ≤ d) (hd : 0 < d) (hc : d^f*Y ≤ (d+Q-1)^f*X) :
    ((Y-X : ℕ):ℝ)*R^30 ≤ X := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  by_cases hxy : X ≤ Y
  · rw [Nat.cast_sub hxy, sub_mul, sub_le_iff_le_add]
    by_cases hf : f = 0
    · subst f
      simp only [pow_zero, one_mul] at hc
      have hy : (Y:ℝ) ≤ X := by exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ R^30)).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg X))
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
    have hw : (f:ℝ) ≤ (f:ℝ)*R^30 :=
      le_mul_of_one_le_right hf0.le (one_le_pow₀ hR)
    have hq : (Q:ℝ)*((f:ℝ)*R^30)*2 ≤ d := by
      convert h using 1
      ring
    have hbase : ((d+Q-1 : ℕ):ℝ) ≤ (d:ℝ)+Q := by exact_mod_cast Nat.sub_le (d+Q) 1
    have hc' : (d:ℝ)^f*Y ≤ ((d:ℝ)+Q)^f*X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase f) (Nat.cast_nonneg X))
      exact_mod_cast hc
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^f*f by positivity)
    calc
      _ = ((d:ℝ)^f*Y)*(f*R^30) := by ring
      _ ≤ ((d+Q:ℝ)^f*X)*(f*R^30) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = ((d+Q:ℝ)^f*(f*R^30))*X := by ring
      _ ≤ ((d:ℝ)^f*(f*R^30+f))*X := mul_le_mul_of_nonneg_right
        (padRatioAux (Nat.cast_nonneg d) (Nat.cast_nonneg Q) hq f hw) (Nat.cast_nonneg X)
      _ = _ := by ring
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hxy).le]
    simp

end Q484.MovingCompare

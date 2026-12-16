import Mathlib

namespace Q484.Tensor

private theorem tileRatioAux {d q w : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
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

set_option maxRecDepth 4096 in
theorem tileRatio {d Q f U : ℕ} (h : Q*f*2*U^300 ≤ d) (hu : 2 ≤ U) :
    ((d+Q-1 : ℕ) : ℝ)^f ≤ (d:ℝ)^f*(1+1/(U:ℝ)^300) := by
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hu0 : 0 < (U:ℝ) := by linarith
  by_cases hf : f = 0
  · subst f
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf
  have h' : (Q:ℝ)*((f:ℝ)*U^300)*2 ≤ d := by
    rw [show (Q:ℝ)*((f:ℝ)*U^300)*2 = (Q:ℝ)*f*2*U^300 by ring]
    exact_mod_cast h
  have hn : (f:ℝ) ≤ (f:ℝ)*U^300 :=
    le_mul_of_one_le_right hf0.le (one_le_pow₀ hu')
  have hbase : ((d+Q-1 : ℕ):ℝ) ≤ (d:ℝ)+Q := by exact_mod_cast Nat.sub_le (d+Q) 1
  refine (pow_le_pow_left₀ (by positivity) hbase f).trans ?_
  refine le_of_mul_le_mul_right ?_ (mul_pos hf0 (pow_pos hu0 300))
  refine (tileRatioAux (Nat.cast_nonneg d) (Nat.cast_nonneg Q) h' f hn).trans ?_
  rw [mul_assoc ((d:ℝ)^f)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg d) f)
  rw [add_mul, one_mul, ← mul_assoc (1 / (U:ℝ)^300),
    mul_comm (1 / (U:ℝ)^300) (f:ℝ), mul_assoc (f:ℝ) (1 / (U:ℝ)^300),
    div_mul_cancel₀ _ (by positivity : (U:ℝ)^300 ≠ 0), mul_one]

theorem tileRatioCancel {d Q f U X Y : ℕ} (h : Q*f*2*U^300 ≤ d) (hu : 2 ≤ U)
    (hd : 0 < d) (hc : d^f*Y ≤ (d+Q-1)^f*X) :
    (Y:ℝ) ≤ (1+1/(U:ℝ)^300)*X := by
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^f by positivity)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tileRatio h hu) (Nat.cast_nonneg X))
  exact_mod_cast hc

end Q484.Tensor

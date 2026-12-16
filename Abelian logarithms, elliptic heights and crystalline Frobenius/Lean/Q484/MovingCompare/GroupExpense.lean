import Mathlib
namespace Q484.MovingCompare

private theorem nat_pow_bound (t : ℕ) : (t:ℝ) + 1 ≤ 2^t := by
  induction t with
  | zero => norm_num
  | succ n h =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem group_extra (T c : ℕ) :
    1 + (c:ℝ) * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤
      (2:ℝ)^((c + T*c + (T*c+1) : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, pow_add, pow_add, pow_succ, pow_mul]
  have h := pow_le_pow_left₀ (show 0 ≤ (T:ℝ)+1 by positivity) (nat_pow_bound T) c
  have hp : (1:ℝ) ≤ ((T:ℝ)+1)^c := one_le_pow₀ (by simp)
  have hq : 1 ≤ ((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1) :=
    one_le_mul_of_one_le_of_one_le hp (by linarith)
  calc
    _ ≤ ((c:ℝ)+1) * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) := by linarith
    _ ≤ (2:ℝ)^c * (((2:ℝ)^T)^c * (((2:ℝ)^T)^c * 2)) := by
      apply mul_le_mul (nat_pow_bound c) _ (by positivity) (by positivity)
      exact mul_le_mul h (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private theorem factorial_power (T : ℕ) : (T.factorial:ℝ) ≤ (2:ℝ)^(T*T) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    refine (mul_le_mul (nat_pow_bound n) ih (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith

theorem group_factorial_cost (T c : ℕ) :
    Real.log ((T.factorial:ℝ)^c) / Real.log 2 ≤ ((T*T*c:ℕ):ℝ) := by
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (factorial_power T) c

theorem group_arch_cost (T c : ℕ) (aMax extra : ℝ) (ha : 0 ≤ aMax)
    (he : 1 + c * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^extra) :
    ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) ≤
      (2:ℝ)^(aMax+extra) := by
  have h : 1 ≤ (2:ℝ)^aMax := Real.one_le_rpow (by norm_num) ha
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (c:ℝ)*((T:ℝ)+1)^c by positivity)
  linarith only [hh]

end Q484.MovingCompare

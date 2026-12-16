import Mathlib
namespace Q484.Upper

theorem towerFourierMass {m d n : ℕ} {R c H : ℝ} (hm : 1 ≤ m)
    (hR : 12 ≤ R) (hc : 1 ≤ c) (hH : H ≤ (m:ℝ)*R^c)
    (hd : (d:ℝ) ≤ R^c) (hn : (n:ℝ) ≤ R^c) :
    ((2*(m:ℝ)^2+1)^d * (2:ℝ)^H)^n ≤ (2:ℝ)^((m:ℝ)*R^(10*c)) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₀ : (0:ℝ) < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hrc : 12 ≤ R^c := hR.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ hc)
  have hm₂ : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have hb : 2*(m:ℝ)^2+1 ≤ (2:ℝ)^(4*(m:ℝ)) := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₂ 2
    calc
      _ ≤ 2*((2:ℝ)^m)^2 + 1 := by linarith
      _ ≤ ((2:ℝ)^m)^4 := by
        have ht : (2:ℝ) ≤ (2:ℝ)^m := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
        nlinarith [sq_nonneg (((2:ℝ)^m)^2-2)]
      _ = _ := by
        rw [mul_comm (4:ℝ), Real.rpow_mul h₂.le, Real.rpow_natCast, Real.rpow_ofNat]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb d)
      (Real.rpow_pos_of_pos h₂ H).le) n).trans ?_
  rw [← Real.rpow_mul_natCast h₂.le, ← Real.rpow_add h₂, ← Real.rpow_mul_natCast h₂.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ (4*(m:ℝ)*R^c + (m:ℝ)*R^c)*R^c :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) hH)
        hn (by positivity) (by positivity)
    _ = (m:ℝ)*(5*R^(c+c)) := by rw [Real.rpow_add h₀]; ring
    _ ≤ (m:ℝ)*(R^c*R^(c+c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)) (by positivity)

end Q484.Upper

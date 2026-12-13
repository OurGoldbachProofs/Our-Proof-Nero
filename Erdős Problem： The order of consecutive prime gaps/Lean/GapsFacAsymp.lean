import GapsSteps
open Filter
namespace Gaps.Fac
private theorem log_fac_lower (k : ℕ) :
    (k:ℝ)*Real.log k ≤ (k:ℝ) + Real.log k.factorial := by
  have hf : (0:ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k)
  have hk : (0:ℝ) < (k:ℝ)^k := by
    cases k
    · simp
    · positivity
  have l := Real.log_le_log hk h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at l
  exact l

theorem log_F (fat : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    k.factorial * Real.exp (-C*k) ≤ (Ffix k : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      |Real.log (F k) - k*Real.log k| ≤ C*k := by
  obtain ⟨C,hC,h⟩ := fat
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h] with k hk
  have a := hk.trans (show (Ffix k:ℝ) ≤ F k by exact_mod_cast Ffix_le_F k)
  have p : (0:ℝ) < k.factorial * Real.exp (-C*k) := by positivity
  have l := Real.log_le_log p a
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at l
  have u := Real.log_le_log (p.trans_le a)
    (show (F k:ℝ) ≤ (k:ℝ)^k by
      exact_mod_cast (F_le_factorial k).trans (Nat.factorial_le_pow k))
  rw [Real.log_pow] at u
  exact abs_le.mpr ⟨by linarith [log_fac_lower k], by linarith [show 0 ≤ (C+1)*k by positivity]⟩

theorem dyadic_example {r k : ℕ} (hr : 1534 ≤ r) (hk : k = 216*2^r)
    (h : (k.factorial:ℝ) ≤ Real.exp (2*k)*(2:ℝ)^(1537*k)*Ffix k) :
    (2:ℝ)^((r-1534)*k) < Ffix k := by
  have kp : (0:ℝ) < k := by rw [hk]; positivity
  have hf : (0:ℝ) < k.factorial := by positivity
  have f : (0:ℝ) < Ffix k := pos_of_mul_pos_right (hf.trans_le h) (by positivity)
  have l := Real.log_le_log hf h
  rw [Real.log_mul (by positivity) f.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow] at l
  have a : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have b : Real.log k = 3 * Real.log 3 + 3 * Real.log 2 + (r:ℝ)*Real.log 2 := by
    rw [hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      show (216:ℝ) = 3^3 * 2^3 by norm_num,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
  have lower := log_fac_lower k
  rw [b] at lower
  apply (Real.log_lt_log_iff (by positivity) f).mp
  rw [Real.log_pow, Nat.cast_mul,Nat.cast_sub hr,Nat.cast_ofNat]
  rw [Nat.cast_mul,Nat.cast_ofNat] at l
  linarith [mul_lt_mul_of_pos_left a kp]

#print axioms log_F
#print axioms dyadic_example
end Gaps.Fac

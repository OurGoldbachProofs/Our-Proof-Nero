import Q484.JointCrystal.SectionRow

namespace Q484.JointCrystal
open Real Filter

theorem sectionCost_exp (d b : ℕ) :
    sectionCost d b ≤ exp ((d : ℝ) + d.factorial + d * ((b : ℝ) + 1)) := by
  have hex (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hb : (2 : ℝ)^b + 1 ≤ exp ((b : ℝ) + 1) := by
    rw [exp_add]
    have hpow : (2 : ℝ)^b ≤ exp (b : ℝ) := by
      simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) htwo b
    calc
      _ ≤ (2 : ℝ)^b * 2 := by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b)]
      _ ≤ _ := mul_le_mul hpow htwo (by norm_num) (exp_pos _).le
  unfold sectionCost
  push_cast
  rw [exp_add, exp_add (d : ℝ), exp_nat_mul, mul_assoc]
  exact mul_le_mul (hex d) (mul_le_mul (hex d.factorial)
    (pow_le_pow_left₀ (by positivity) hb d) (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le

theorem sectionCost_eventually (d : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ C * (m : ℝ)^3 →
      sectionCost d b ≤ exp ((m : ℝ)^4) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((d : ℝ) + d.factorial + d + d*C)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with m hm hm1
  intro b hb
  apply (sectionCost_exp d b).trans
  apply exp_le_exp.mpr
  have ht := hN.trans (Nat.cast_le.mpr hm)
  have h1 : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (m : ℝ)^3),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d : ℝ) + d.factorial + d)]

theorem sectionCost_cubic (d C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, b ≤ C * m^3 →
      sectionCost d b ≤ exp ((m : ℝ)^4) := by
  filter_upwards [sectionCost_eventually d C] with m hm
  intro b hb
  exact hm b (by exact_mod_cast hb)

end Q484.JointCrystal

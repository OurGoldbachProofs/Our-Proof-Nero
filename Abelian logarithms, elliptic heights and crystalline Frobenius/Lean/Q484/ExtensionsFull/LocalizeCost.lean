import Q484.Scales.Paper

namespace Q484.ExtensionsFull
open Filter Q484.Scales
set_option maxHeartbeats 2500000

theorem localized_cost_dual {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (F C power z T' : ℝ) (hC : 0 ≤ C) (hz : F + 1 ≤ 10*z)
    (hT' : max C power + 2 ≤ T') :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      ∀ n : ℕ, n ≤ auxU k (m i) → ∀ mass Zbound ε : ℝ,
      0 ≤ mass → 0 ≤ Zbound → 0 ≤ ε →
      mass ≤ (2:ℝ)^(P*R^F) → Zbound ≤ (2:ℝ)^(P*R^C) → ε ≤ (2:ℝ)^(-P*R^T') →
      mass^n ≤ (2:ℝ)^(P*R^(10*z)) ∧
      (n:ℝ)*ε*(Zbound+ε)^(n-1) ≤ (2:ℝ)^(-3*P*R^power) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 6),
    (scale.U_R k 1 zero_lt_one).def zero_lt_one] with i hm hd hr hu
  intro P R n hn mass Zbound ε hm₀ hz₀ he₀ hmass hZ he
  have hr6 : 6 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hp : 1 ≤ P := by
    unfold P precision
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hp0 : 0 ≤ P := zero_le_one.trans hp
  have hnR : (n : ℝ) ≤ R := by
    simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (smoothR_pos _),
      one_mul] at hu
    exact (Nat.cast_le.mpr hn).trans hu
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hone : (1 : ℝ) ≤ 2 := by norm_num
  constructor
  · refine (pow_le_pow_left₀ hm₀ hmass n).trans ?_
    rw [← Real.rpow_mul_natCast htwo.le]
    apply Real.rpow_le_rpow_of_exponent_le hone
    refine (mul_le_mul_of_nonneg_left hnR (by positivity : 0 ≤ P*R^F)).trans ?_
    rw [mul_assoc, show R^F * R = R^(F+1) by rw [Real.rpow_add hr0, Real.rpow_one]]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hz) hp0
  have hbase : 1 ≤ (2:ℝ)^(P*R^C) := Real.one_le_rpow hone (by positivity)
  have he1 : ε ≤ 1 := he.trans (Real.rpow_le_one_of_one_le_of_nonpos hone
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0) (by positivity)))
  have hsum : Zbound + ε ≤ (2:ℝ)^(P*R^C+1) := by
    rw [Real.rpow_add htwo, Real.rpow_one]
    linarith only [hZ, he1, hbase]
  have hn2 : (n : ℝ) ≤ (2:ℝ)^(n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  refine (mul_le_mul (mul_le_mul hn2 he he₀ (by positivity))
    ((pow_le_pow_left₀ (add_nonneg hz₀ he₀) hsum (n-1)).trans
      (pow_le_pow_right₀ (Real.one_le_rpow hone (by positivity)) (Nat.sub_le n 1)))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast htwo.le, ← Real.rpow_add htwo, ← Real.rpow_add htwo]
  apply Real.rpow_le_rpow_of_exponent_le hone
  let K := P*R^(max C power)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hp
    (Real.one_le_rpow hr1 (hC.trans (le_max_left _ _)))
  have hK0 := zero_le_one.trans hK
  have hc : P*R^C ≤ K := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) hp0
  have ht : P*R^power ≤ K := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_right _ _)) hp0
  have hl : 6 * (K*R) ≤ P*R^T' := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 hT') hp0)
    rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc P]
    change 6 * (K*R) ≤ K * R^2
    nlinarith only [mul_le_mul_of_nonneg_left hr6 (mul_nonneg hK0 hr0.le)]
  have hprod := mul_le_mul (add_le_add hc hK) hnR (Nat.cast_nonneg n) (by positivity)
  linarith only [hprod, hnR, hl, ht, le_mul_of_one_le_left hr0.le hK,
    le_mul_of_one_le_right hK0 hr1]

theorem localized_cost {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (C power z T' : ℝ) (hC : 0 ≤ C) (hz : C + 1 ≤ 10*z)
    (hT' : max C power + 2 ≤ T') :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      ∀ n : ℕ, n ≤ auxU k (m i) → ∀ mass Zbound ε : ℝ,
      0 ≤ mass → 0 ≤ Zbound → 0 ≤ ε →
      mass ≤ (2:ℝ)^(P*R^C) → Zbound ≤ (2:ℝ)^(P*R^C) → ε ≤ (2:ℝ)^(-P*R^T') →
      mass^n ≤ (2:ℝ)^(P*R^(10*z)) ∧
      (n:ℝ)*ε*(Zbound+ε)^(n-1) ≤ (2:ℝ)^(-3*P*R^power) :=
  localized_cost_dual scale ha k C C power z T' hC hz hT'

end Q484.ExtensionsFull

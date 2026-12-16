import Q484.Scales.Absorption

namespace Q484.Corners
open Filter Q484.Scales
set_option maxHeartbeats 1200000

theorem subbox_budget {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (C z c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      ∀ {k : ℕ} (f : Fin k → ℤ), (k:ℝ) ≤ R^z →
        (∀ j, ((f j).natAbs:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^a*R^c) →
        2 * ⌈R⌉₊^3 * (5 * ∑ j, (f j).natAbs) ≤
          ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ := by
  filter_upwards [h.absorb 0 80 0 (3+z+c-C) ha,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_gt_atTop 0)] with i hi hr hd
  intro R k f hk hf
  have hR : 1 ≤ R := hr
  have hRp : 0 < R := by linarith
  have hD : (0:ℝ) < D i := by exact_mod_cast hd
  have hceil : (⌈R⌉₊:ℝ) ≤ 2 * R := by
    linarith [Nat.ceil_lt_add_one hRp.le]
  have hp : 80 * R^3 * R^z * R^c ≤ (D i:ℝ)^a * R^C := by
    simp only [Real.rpow_zero, mul_one] at hi
    change 80 * R^(3+z+c-C) ≤ (D i:ℝ)^a at hi
    rw [Real.rpow_sub hRp, Real.rpow_add hRp, Real.rpow_add hRp,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← mul_div_assoc] at hi
    simpa only [mul_assoc] using (div_le_iff₀ (Real.rpow_pos_of_pos hRp C)).mp hi
  have hs : (∑ j, ((f j).natAbs:ℝ)) ≤ R^z * ((m i:ℝ)*(D i:ℝ)^a*R^c) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 2 * (2*R)^3 * (5 * (R^z * ((m i:ℝ)*(D i:ℝ)^a*R^c))) := by gcongr
    _ = (m i:ℝ)*(D i:ℝ)^a * (80 * R^3 * R^z * R^c) := by ring
    _ ≤ (m i:ℝ)*(D i:ℝ)^a * ((D i:ℝ)^a * R^C) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [two_mul a, Real.rpow_add hD]; ring

theorem subbox_budget_atomic {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (C z : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      ∀ {k : ℕ} (f : Fin k → ℤ), (k:ℝ) ≤ R^z →
        (∀ j, (f j).natAbs ≤ m i) →
        2 * ⌈R⌉₊^3 * (5 * ∑ j, (f j).natAbs) ≤
          ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ := by
  filter_upwards [subbox_budget h ha C z 0,
    h.D_top.eventually (eventually_ge_atTop 1)] with i hi hd
  intro R k f hk hf
  apply hi f hk
  intro j
  rw [Real.rpow_zero, mul_one]
  exact (Nat.cast_le.mpr (hf j)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd) ha.le))

end Q484.Corners

import Q484.Upper.TowerFourierSide
import Q484.Scales.Absorption

namespace Q484.Upper
open Q484.Scales Filter

theorem boxFourierWidth {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (_hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let L := ⌈precision a (m i) (D i)*R^s⌉₊
      ∀ k₃ : ℕ, k₃ ≤ ⌈R⌉₊^3 → ∀ C : ℝ, s+20 ≤ C →
        4*⌈R⌉₊^3*(4*k₃*L) ≤ ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ := by
  filter_upwards [scale.absorb k 1 0 (-s) (show 0 < 2*a by positivity),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i hD hr hm
  intro R L k₃ hk₃ C hC
  change 2 ≤ R at hr
  have hR : 0 < R := by linarith
  have hceil : (⌈R⌉₊:ℝ) ≤ R^2 := by
    nlinarith [Nat.ceil_lt_add_one hR.le]
  have hwidth : (k₃:ℝ) ≤ R^(6:ℝ) := by
    refine (Nat.cast_le.mpr hk₃).trans ?_
    rw [Nat.cast_pow, Real.rpow_ofNat, show (6:ℕ) = 2*3 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hceil _
  have hbase : 1 ≤ precision a (m i) (D i)*R^s := by
    simp only [Real.rpow_zero, one_mul] at hD
    have hp : R^(-s) ≤ precision a (m i) (D i) :=
      hD.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm))
    have hprod := mul_le_mul_of_nonneg_right hp (Real.rpow_pos_of_pos hR s).le
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero] at hprod
    exact hprod
  have hL : (L:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^(s+1) := by
    rw [Real.rpow_add hR, Real.rpow_one, ← mul_assoc]
    change (L:ℝ) ≤ precision a (m i) (D i)*R^s*R
    refine (Nat.ceil_lt_add_one (zero_le_one.trans hbase)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hr (zero_le_one.trans hbase)]
  exact towerFourierSide hr hwidth hL (by linarith)

end Q484.Upper

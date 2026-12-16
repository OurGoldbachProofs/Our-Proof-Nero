import Q484.Scales.LogScale

namespace Q484.Upper
open Q484.Scales Filter

theorem towerFourierSide {m D k L : ℕ} {R a c z C : ℝ}
    (hR : 2 ≤ R) (hk : (k:ℝ) ≤ R^z)
    (hL : (L:ℝ) ≤ (m:ℝ)*(D:ℝ)^(2*a)*R^c) (hC : c+z+10 ≤ C) :
    4*⌈R⌉₊^3*(4*k*L) ≤ ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊ := by
  have hR0 : 0 < R := by linarith
  have hceil : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hR0.le]
  have h7 : 128 ≤ R^7 := by
    exact le_trans (by norm_num : (128:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hR 7)
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 4*(2*R)^3*(4*R^z*((m:ℝ)*(D:ℝ)^(2*a)*R^c)) := by gcongr
    _ = (m:ℝ)*(D:ℝ)^(2*a)*(R^c*R^z*R^3*128) := by ring
    _ ≤ (m:ℝ)*(D:ℝ)^(2*a)*(R^c*R^z*R^3*R^7) := by gcongr
    _ = (m:ℝ)*(D:ℝ)^(2*a)*R^(c+z+10) := by
      rw [Real.rpow_add hR0 (c+z) 10, Real.rpow_add hR0 c z, Real.rpow_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hC) (by positivity)

theorem towerFourierSideEventually {m D : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (a c z C : ℝ) (hC : c+z+10 ≤ C) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      ∀ k L : ℕ, (k:ℝ) ≤ R^z → (L:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^c →
        4*⌈R⌉₊^3*(4*k*L) ≤ ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ := by
  filter_upwards [(smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i hi
  intro R k L hk hL
  exact towerFourierSide hi hk hL hC

end Q484.Upper
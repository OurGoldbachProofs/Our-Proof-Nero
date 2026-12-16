import Q484.Scales.Absorption

namespace Q484.Corners
open Filter Q484.Scales

theorem subbox_scale_of_pos {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let n := ⌊(m i : ℝ) * (D i : ℝ) ^ (2*a) * smoothR (m i) ^ C⌋₊
      0 < n ∧ n ≤ (m i)^k := by
  filter_upwards [h.precision_square a C, h.absorb k 1 0 (-C) (show 0 < 2*a by positivity),
    h.m_top.eventually (eventually_ge_atTop 1)] with i hs hr hm
  intro n
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hR := Real.rpow_pos_of_pos (smoothR_pos (m i)) C
  simp only [Real.rpow_zero, mul_one, one_mul, Real.rpow_neg (smoothR_pos (m i)).le] at hr
  have h₁ : 1 ≤ (m i : ℝ) * (D i : ℝ) ^ (2*a) * smoothR (m i) ^ C := by
    rw [mul_assoc]
    apply one_le_mul_of_one_le_of_one_le hm'
    exact (div_le_iff₀ hR).mp (by simpa only [one_div] using hr)
  refine ⟨Nat.floor_pos.mpr h₁, le_trans ?_ (Nat.pow_le_pow_right hm hk)⟩
  have hn : (n : ℝ) ≤ (m i : ℝ)^2 := (Nat.floor_le (zero_le_one.trans h₁)).trans hs
  exact_mod_cast hn

theorem subbox_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b) (C : ℝ) :
    ∀ᶠ i in atTop,
      let a : ℝ := 1 / (100 * (b : ℝ) * k)
      let n := ⌊(m i : ℝ) * (D i : ℝ) ^ (2*a) * smoothR (m i) ^ C⌋₊
      0 < n ∧ n ≤ (m i)^k := by
  have hk' : 0 < k := by omega
  have hb' : 0 < b := hb
  exact subbox_scale_of_pos h hk (a := 1 / (100 * (b : ℝ) * k)) (by positivity) C

end Q484.Corners

import Q484.Scales.Absorption

namespace Q484.Arch

open Filter Q484.Scales

/-- L875–879. The exponent c may vary with the desired accuracy.
The exponent 2 and the face margin exponent 40 do not. -/
theorem cutoff_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let R := ⌊smoothR (m i)⌋₊
      let L := ⌈precision a (m i) (D i) * smoothR (m i) ^ c⌉₊
      0 < R ∧ 0 < L ∧ L ≤ m i ^ 2 ∧ L * R ^ 40 ≤ m i ^ k := by
  filter_upwards [h.precision_square a (c + 41),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with i hs hr hm hd
  let x := smoothR (m i)
  let y := precision a (m i) (D i) * x ^ c
  have hx : 2 ≤ x := hr
  have hx' : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hy : 1 ≤ y := by
    unfold y precision
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
        (Real.one_le_rpow (by exact_mod_cast hd) (by positivity)))
      (Real.one_le_rpow hx' hc)
  have hR : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx'
  have hL : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hy)
  have hb : ⌈y⌉₊ * ⌊x⌋₊ ^ 40 ≤ m i ^ 2 := by
    have hy' : (⌈y⌉₊ : ℝ) ≤ y * x := by
      have he := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
      nlinarith
    have hh : (⌈y⌉₊ : ℝ) * (⌊x⌋₊ : ℝ) ^ 40 ≤ (m i : ℝ) ^ 2 := by
      refine (mul_le_mul hy' (pow_le_pow_left₀ (by positivity) (Nat.floor_le hxp.le) 40)
        (by positivity) (mul_nonneg (zero_le_one.trans hy) hxp.le)).trans ?_
      refine le_trans (le_of_eq ?_) hs
      change y * x * x ^ 40 = precision a (m i) (D i) * x ^ (c + 41)
      rw [Real.rpow_add hxp, Real.rpow_ofNat]
      unfold y
      ring
    exact_mod_cast hh
  exact ⟨hR, hL, (Nat.le_mul_of_pos_right _ (pow_pos hR 40)).trans hb,
    hb.trans (Nat.pow_le_pow_right hm hk)⟩

/-- Absorb the fixed Fourier decay constant and both ceiling operations
by one additional power of the smooth scale. -/
theorem fourier_cutoff {m D : ℕ → ℕ} (h : PaperScale m D)
    {a b c C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C)
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let q := ⌈precision a (m i) (D i) * x ^ b⌉₊
      let L := ⌈precision a (m i) (D i) * x ^ (b + c + 1)⌉₊
      0 < ⌊x⌋₊ ∧ 0 < L ∧ L ≤ m i ^ 2 ∧ L * ⌊x⌋₊ ^ 40 ≤ m i ^ k ∧
        8 * (C * q / (x ^ c)⁻¹) ≤ L := by
  filter_upwards [cutoff_budget h ha (show 0 ≤ b + c + 1 by positivity) hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (16 * C)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with i hcut hr hx hm hd
  refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2, ?_⟩
  let x := smoothR (m i)
  let y := precision a (m i) (D i) * x ^ b
  have hxp := smoothR_pos (m i)
  have hy : 1 ≤ y := by
    unfold y precision
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
        (Real.one_le_rpow (by exact_mod_cast hd) (by positivity)))
      (Real.one_le_rpow hx hb)
  have hq : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hy)]
  refine le_trans ?_ (Nat.le_ceil _)
  change 8 * (C * (⌈y⌉₊ : ℝ) / (x ^ c)⁻¹) ≤ precision a (m i) (D i) * x ^ (b + c + 1)
  have hxp' : 0 < x := hxp
  rw [div_inv_eq_mul, Real.rpow_add hxp', Real.rpow_one, Real.rpow_add hxp']
  calc
    _ ≤ 8 * (C * (2 * y) * x ^ c) := by gcongr
    _ = 16 * C * (y * x ^ c) := by ring
    _ ≤ x * (y * x ^ c) := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (zero_le_one.trans hy) (Real.rpow_pos_of_pos hxp' c).le)
    _ = _ := by unfold y; ring

end Q484.Arch

import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

set_option maxHeartbeats 1500000

private theorem grid_width {N W : ℕ} {s : ℝ} (hs : 0 < s)
    (hn : s ≤ N) (hw : 8 * (W : ℝ)^40 ≤ s) :
    ∃ D : ℕ, (s⁻¹ + 3 * s⁻¹) * N ≤ D ∧ D * W ^ 40 ≤ N := by
  let D := ⌈(s⁻¹ + 3 * s⁻¹) * N⌉₊
  refine ⟨D, Nat.le_ceil _, ?_⟩
  have hd : (D : ℝ) ≤ (s⁻¹ + 3 * s⁻¹) * N + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hds : (D : ℝ) * s ≤ 8 * N := by
    calc
      _ ≤ ((s⁻¹ + 3 * s⁻¹) * N + 1) * s := mul_le_mul_of_nonneg_right hd hs.le
      _ = 4 * N + s := by field_simp; ring
      _ ≤ _ := by linarith
  have hh := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) D)
  have h : (D : ℝ) * (W : ℝ)^40 ≤ (N : ℝ) := by linarith
  exact_mod_cast h

theorem grid_margin {m D : ℕ → ℕ} (h : PaperScale m D) (d p k : ℕ) (hk : 0 < k)
    (c T : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ i in atTop, ∃ W D : ℕ,
      let N := m i ^ k
      let R := ⌊smoothR (m i)⌋₊
      let margin := 8 * (smoothR (m i)^b)⁻¹
      0 < N ∧ 1 ≤ (W : ℝ) ∧ T ≤ W ∧ 8 * margin ≤ ((W : ℝ) ^ c)⁻¹ ∧
      1 / (N : ℝ) ≤ 8 * margin ∧ 0 < margin ∧ margin ≤ 1 ∧ 0 < margin ∧
      (margin + 3 * margin) * N ≤ D ∧ D * W ^ 40 ≤ N ∧
      (2 * d + p) * R ^ 40 ≤ W ^ 40 := by
  filter_upwards [eventually_ge_atTop ⌈2 * max c 40 + 1⌉₊] with b hb
  let u : ℝ := b
  have hu : 2 * max c 40 + 1 ≤ u := (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have hsmall := ((h.R_D u zero_lt_one).trans (h.D_m 1 zero_lt_one)).def
    (show (0:ℝ) < 1 by norm_num)
  have ht := smooth_top.comp h.m_top
  filter_upwards [hsmall, ht.eventually (eventually_ge_atTop (64 : ℝ)),
    ht.eventually (eventually_ge_atTop (T+1)),
    ht.eventually (eventually_ge_atTop ((↑(2 * d + p : ℕ) : ℝ))),
    h.m_top.eventually (eventually_gt_atTop 0)] with i hi hr hT hg hm
  let r := smoothR (m i)
  let R := ⌊r⌋₊
  let W := R^2
  change 64 ≤ r at hr
  change T + 1 ≤ r at hT
  change (↑(2 * d + p : ℕ) : ℝ) ≤ r at hg
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hs : 0 < r ^ u := by positivity
  have hN : r ^ u ≤ ((m i ^ k : ℕ) : ℝ) := by
    have hmi : r ^ u ≤ (m i : ℝ) := by
      change ‖r ^ u‖ ≤ 1 * ‖(m i : ℝ) ^ (1 : ℝ)‖ at hi
      simpa [Real.norm_eq_abs, abs_of_pos hs, abs_of_nonneg (Nat.cast_nonneg (m i) : (0:ℝ) ≤ _)] using hi
    exact hmi.trans (Nat.cast_le.mpr (Nat.le_self_pow hk.ne' _))
  have hR : 2 * d + p ≤ R := (Nat.le_floor hg)
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hr1)
  have hRW : R ≤ W := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _
  have hW : 1 ≤ (W : ℝ) := by exact_mod_cast hR1.trans hRW
  have hTW : T ≤ (W : ℝ) := by
    have hl : r < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    exact le_trans (by linarith : T ≤ (R : ℝ)) (Nat.cast_le.mpr hRW)
  have hpow (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ max c 40) :
      64 * (W : ℝ)^a ≤ r ^ u := by
    have hw : (W : ℝ) ≤ r ^ (2 : ℝ) := by
      rw [show W = R^2 from rfl, Nat.cast_pow, Real.rpow_two]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr0.le) _
    calc
      _ ≤ r * (r ^ (2 : ℝ)) ^ a :=
        mul_le_mul hr (Real.rpow_le_rpow (Nat.cast_nonneg _) hw ha) (by positivity) hr0.le
      _ = r ^ (2 * a + 1) := by rw [← Real.rpow_mul hr0.le, Real.rpow_add_one hr0.ne', mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hw40 := hpow 40 (by norm_num) (le_max_right _ _)
  rw [show (40:ℝ) = ((40:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hw40
  have hs8 : 0 < r ^ u / 8 := by positivity
  obtain ⟨D',hd,hcap⟩ := grid_width (W := W) (N := m i ^ k) hs8
    (by linarith) (by linarith)
  have he : 8 * (smoothR (m i)^b)⁻¹ = (r ^ u / 8)⁻¹ := by
    unfold u r
    rw [Real.rpow_natCast, inv_div, div_eq_mul_inv]
  simp only [he]
  refine ⟨W,D',pow_pos hm _,hW,hTW,?_,?_,inv_pos.mpr hs8,?_,inv_pos.mpr hs8,hd,hcap,?_⟩
  · have hp := hpow c hc.le (le_max_left _ _)
    change 8 * (r ^ u / 8)⁻¹ ≤ ((W : ℝ)^c)⁻¹
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hs8 (Real.rpow_pos_of_pos (by linarith) c)]
    linarith
  · apply (one_div_le_one_div_of_le hs8 (show r ^ u / 8 ≤ ((m i ^ k : ℕ) : ℝ) by linarith)).trans
    rw [one_div]
    linarith [inv_pos.mpr hs8]
  · apply inv_le_one_of_one_le₀
    have hw1 : 1 ≤ (W : ℝ)^40 := one_le_pow₀ hW
    linarith
  · change (2 * d + p) * R ^ 40 ≤ (R^2)^40
    rw [sq, mul_pow]
    exact Nat.mul_le_mul_right _ (hR.trans (Nat.le_self_pow (by decide) _))

end Q484.FourierCut

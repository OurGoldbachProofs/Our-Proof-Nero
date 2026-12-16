import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

theorem pole_scale_bound {m D : ℕ → ℕ} (h : PaperScale m D)
    {B u : ℝ} (hB : 1 ≤ B) (hu : 0 ≤ u) (k : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let margin := (x ^ u)⁻¹
      (x ^ (u + 1))⁻¹ ≤ margin ∧ (x ^ (u + 1))⁻¹ ≤ margin / (2 * B) ∧
      B * (margin ^ k)⁻¹ ≤ (2 : ℝ) ^ ⌈x ^ 2⌉₊ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop (2 * B)),
    (smooth_top.comp h.m_top).eventually
      (eventually_ge_atTop ((B + (k : ℝ) * u) / Real.log 2))] with i hx ht
  intro x margin
  change 2 * B ≤ x at hx
  change (B + (k : ℝ) * u) / Real.log 2 ≤ x at ht
  have hx1 : 1 ≤ x := by linarith
  have xp : 0 < x := zero_lt_one.trans_le hx1
  have bp : 0 < B := zero_lt_one.trans_le hB
  have he : (x ^ (u + 1))⁻¹ = margin / x := by
    rw [Real.rpow_add xp, Real.rpow_one, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have mp : 0 < margin := by unfold margin; positivity
  refine ⟨he.le.trans (div_le_self mp.le hx1),
    he.le.trans (div_le_div_of_nonneg_left mp.le (by positivity) hx), ?_⟩
  unfold margin
  rw [inv_pow, inv_inv]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul bp.ne' (by positivity), Real.log_pow, Real.log_rpow xp, Real.log_pow]
  have ha : Real.log B ≤ B * x :=
    (show Real.log B ≤ B by linarith [Real.log_le_sub_one_of_pos bp]).trans
      (le_mul_of_one_le_right bp.le hx1)
  have hb := mul_le_mul_of_nonneg_left
    (show Real.log x ≤ x by linarith [Real.log_le_sub_one_of_pos xp])
    (show 0 ≤ (k : ℝ) * u by positivity)
  have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog).mp ht) xp.le
  have hd := mul_le_mul_of_nonneg_right (Nat.le_ceil (x ^ 2)) hlog.le
  linarith

theorem pole_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {B u : ℝ} (hB : 1 ≤ B) (hu : 0 ≤ u) (k : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let margin := (x ^ u)⁻¹
      (x ^ (u + 1))⁻¹ ≤ margin ∧ (x ^ (u + 1))⁻¹ ≤ margin / (2 * B) ∧
      ∃ w : ℕ, w ≤ ⌈x ^ 2⌉₊ ∧ B * (margin ^ k)⁻¹ ≤ (2 : ℝ) ^ w := by
  filter_upwards [pole_scale_bound h hB hu k] with i hi
  exact ⟨hi.1, hi.2.1, _, le_rfl, hi.2.2⟩

end Q484.FourierCut

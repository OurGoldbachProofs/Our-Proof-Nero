import Q484.TraceFull.AsymOriginal

namespace Q484.ThetaPlace
open Q484.Quant Q484.Scales NumberField Module Filter

set_option maxHeartbeats 800000 in
/-- Rescale the weight by the ratio of the two precisions. -/
theorem asymOriginalHalf {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (p e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F] (H w : ℝ),
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m i : ℝ)^e →
      H ≤ (m i : ℝ) * smoothR (m i)^C → (D i : ℝ)^(-a) / 2 ≤ w →
      Real.logb 2 p ≤ precision ((1+θ)*a/2) (m i) (D i) / 3 ∧
      (upperQ (θ*a) (m i) (D i) : ℝ) ≤ 2 * precision ((1+θ)*a/2) (m i) (D i) / 3 ∧
      Real.logb 2 (finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
        2 * upperQ (θ*a) (m i) (D i) + ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤
        w * (precision ((1+θ)*a/2) (m i) (D i) / 3 - Real.logb 2 p) := by
  filter_upwards [Q484.TraceFull.asymOriginalHalf h hk (mul_pos ht ha) p e C,
    h.D_top.eventually (eventually_gt_atTop 0)] with i orig hd
  intro F _ _ H w hF hH hw
  have hd1 : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hs : 1 ≤ (D i : ℝ)^(a - θ*a) :=
    Real.one_le_rpow hd1 (sub_nonneg.mpr (mul_le_of_le_one_left ha.le ht1.le))
  have hw' : (D i : ℝ)^(-(θ*a)) / 2 ≤ w * (D i : ℝ)^(a - θ*a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (zero_le_one.trans hs))
    rw [div_mul_eq_mul_div, ← Real.rpow_add hd0, show -a + (a - θ*a) = -(θ*a) by ring]
  obtain ⟨hp,hq,hbudget⟩ := orig F H _ hF hH hw'
  have hprec : (D i : ℝ)^(a - θ*a) * precision (θ*a) (m i) (D i) =
      precision ((1+θ)*a/2) (m i) (D i) := by
    unfold precision
    rw [mul_left_comm, ← Real.rpow_add hd0, show a - θ*a + 2*(θ*a) = 2*((1+θ)*a/2) by ring]
  have hle : precision (θ*a) (m i) (D i) ≤ precision ((1+θ)*a/2) (m i) (D i) :=
    (le_mul_of_one_le_left (by unfold precision; positivity : 0 ≤ precision (θ*a) (m i) (D i)) hs).trans hprec.le
  refine ⟨hp.trans (by linarith only [hle]), hq.trans (by linarith only [hle]), hbudget.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ((show 0 ≤ (D i : ℝ)^(-a) / 2 by positivity).trans hw)
  rw [mul_sub, ← mul_div_assoc, hprec]
  have hlog : 0 ≤ Real.logb 2 p := by
    by_cases hp0 : p = 0
    · simp [hp0, Real.logb]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0)
  exact sub_le_sub_left (le_mul_of_one_le_left hlog hs) _

end Q484.ThetaPlace


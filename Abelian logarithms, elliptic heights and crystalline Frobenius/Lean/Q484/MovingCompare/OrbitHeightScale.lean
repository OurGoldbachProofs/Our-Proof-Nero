import Q484.MovingCompare.OrbitScaleLoss

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem orbit_height_scale {m D : ℕ → ℕ} (scale : PaperScale m D) (k C : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let W := (m i : ℝ) * smoothR (m i) ^ ((C + 130 : ℕ) : ℝ)
      let R := smoothR (m i)
      let u := auxU k (m i)
      1 ≤ W ∧ (u : ℝ) ≤ W ∧ 128 * (u : ℝ) ≤ R ∧
      200 * (u : ℝ) * (W * R) ≤ precision a (m i) (D i) ∧
      0 ≤ precision a (m i) (D i) ∧
      2 * precision a (m i) (D i) ≤ precision a (m i) (D i) * R := by
  filter_upwards [orbit_scale_loss scale k (C+1) ha,
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1/128 by norm_num),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hs hu hm hr
  have hR : 1 ≤ smoothR (m i) := hr
  have hM : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  rw [Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (smoothR_pos _)] at hu
  have h128 : 128 * (auxU k (m i) : ℝ) ≤ smoothR (m i) := by linarith only [hu]
  have hw : smoothR (m i) ≤ (m i : ℝ) * smoothR (m i) ^ ((C + 130 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg (smoothR_pos _).le _) hM)
    simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ C+130 by omega)
  obtain ⟨hp, _, hU, hlast⟩ := hs
  refine ⟨hR.trans hw, le_trans (by linarith only [h128,hU]) hw, h128,
    ?_, by unfold precision; positivity, hlast⟩
  rw [Real.rpow_natCast, show C+1+130 = C+130+1 by omega, pow_succ, ← mul_assoc
    (m i : ℝ)] at hp
  simpa only [Real.rpow_natCast] using hp

end Q484.MovingCompare

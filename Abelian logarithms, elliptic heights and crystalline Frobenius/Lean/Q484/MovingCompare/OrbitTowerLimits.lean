import Q484.MovingCompare.OrbitScaleLoss

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem eventual_orbit_tower_limits {m D : ℕ → ℕ} (scale : PaperScale m D) (k C : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let u := auxU k (m i)
      let R := smoothR (m i)
      let W := (m i:ℝ)*R^((C+135:ℕ):ℝ)
      4 ≤ m i ∧ 4 ≤ R ∧ 16*W ≤ precision a (m i) (D i) ∧
      (∀ f : ℕ, f ≤ u → f ≤ m i) ∧
      (∀ dim : ℕ, dim ≤ 2^(u/2) → dim ≤ 2^(m i^4)) := by
  filter_upwards [orbit_scale_loss scale k (C+5) ha,
    scale.m_top.eventually (eventually_ge_atTop 4),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    (scale.U_R k 1 (by norm_num : (0:ℝ)<1)).def zero_lt_one,
    scale.precision_square 0 1] with i h hm hr hu hw
  intro u R W
  have hm₁ : (0:ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  have hr₁ : 4 ≤ R := hr
  have hu' : (u:ℝ) ≤ R := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos (smoothR_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))),one_mul] using hu
  have hr' : R ≤ m i := by
    apply le_of_mul_le_mul_left _ hm₁
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_one,sq] using hw
  have hm' : u ≤ m i := by exact_mod_cast (hu'.trans hr')
  obtain ⟨hp,hW,hU,_⟩ := h
  change 200*(u:ℝ)*W ≤ precision a (m i) (D i) at hp
  change 1 ≤ W at hW
  change 1 ≤ (u:ℝ) at hU
  refine ⟨hm,hr₁,?_,fun _ hf => hf.trans hm',?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hU]) (zero_le_one.trans hW)) hp
  · intro dim hd
    exact hd.trans (Nat.pow_le_pow_right (by decide) ((Nat.div_le_self u 2).trans
      (hm'.trans (le_self_pow₀ (by omega) (by decide)))))

end Q484.MovingCompare

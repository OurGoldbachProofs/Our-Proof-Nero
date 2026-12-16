import Q473Plus.Surface.RationalOpen
import Q473Plus.Surface.FullSmall

namespace Q473Plus.Surface
open NormedSpace Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem integral_exp_near (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius) :
    ∀ᶠ T in 𝓝 (0 : SurfaceEnd p), ∃ W, exp T = rationalOperator p W := by
  have ct : ContinuousAt exp (0 : SurfaceEnd p) :=
    (hasFDerivAt_exp_zero_of_radius_pos hr).continuousAt
  have lim : Tendsto (fun T : SurfaceEnd p => exp T - 1) (𝓝 0) (𝓝 0) := by
    simpa using (ct.tendsto.sub_const (1 : SurfaceEnd p))
  filter_upwards [lim.eventually (rational_open p)] with T hT
  obtain ⟨W,hW⟩ := hT
  refine ⟨W+1,?_⟩
  rw [map_add,rationalOperator_one,hW,sub_add_cancel]

theorem integral_exp_unit (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius) :
    ∀ᶠ T in 𝓝 (0 : SurfaceEnd p), ∃ W : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p],
      exp T = rationalOperator p W.val := by
  have lim : Tendsto (fun T : SurfaceEnd p => -T) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (Neg.neg : SurfaceEnd p → SurfaceEnd p)).tendsto 0
  filter_upwards [integral_exp_near hr,lim.eventually (integral_exp_near hr),
    Metric.eball_mem_nhds (0 : SurfaceEnd p) hr,
    lim.eventually (Metric.eball_mem_nhds (0 : SurfaceEnd p) hr)] with T hT hN sm sn
  obtain ⟨W,hW⟩ := hT
  obtain ⟨V,hV⟩ := hN
  refine ⟨⟨W,V,?_,?_⟩,hW⟩
  · apply rationalOperator_inj p
    rw [rationalOperator_mul,rationalOperator_one,← hW,← hV,
      ← exp_add_of_commute_of_mem_ball (Commute.refl T).neg_right sm sn,add_neg_cancel,exp_zero]
  · apply rationalOperator_inj p
    rw [rationalOperator_mul,rationalOperator_one,← hW,← hV,
      ← exp_add_of_commute_of_mem_ball (Commute.refl T).neg_left sn sm,neg_add_cancel,exp_zero]

end Q473Plus.Surface

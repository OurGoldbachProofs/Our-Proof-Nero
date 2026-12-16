import Q484.CompareFull.TestBudget
import Q484.General.Section
import Q484.Readout.Functional
import Q484.Scales.Height
import Q484.Stopping.ComplexRank

import Q484.Main.Dimension
namespace Q484.QuantTheta
open Filter Q484.Main Q484.Scales Q484.Stopping Q484.Readout
open scoped Classical
set_option maxHeartbeats 1400000

theorem cut_ne_bot {κ : Type} [Fintype κ] [DecidableEq κ] (F : Set (κ → ℤ))
    (c : κ → ℤ)
    (h : 2 ≤ Module.finrank ℂ (equationSpace ℂ F)) :
    (equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ c) :
      Submodule ℚ (κ → ℚ)) ≠ ⊥ := by
  intro hzero
  let f := (integralForm ℚ c).comp (equationSpace ℚ F).subtype
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hm : x.val - y.val ∈ equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ c) := by
      refine ⟨(equationSpace ℚ F).sub_mem x.property y.property, LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub]
      exact sub_eq_zero.mpr he
    rw [hzero] at hm
    exact hm
  have hr := h.trans (complex_rank_le_integral F)
  rw [← rational_equation_rank] at hr
  have hl := hr.trans (LinearMap.finrank_le_finrank_of_injective hi)
  simpa using hl

theorem two_samples {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : U.det ≠ 0) (b : ι → ℂ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Submodule ℂ (PowerSpace ι k),
      (∀ u : ι → ℂ, ∀ y ∈ W, tensorShear k u y ∈ W) →
      Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ Module.finrank ℂ W := by
  cases k with
  | zero => omega
  | succ k =>
    exact eventually_two_samples hτ (isUnit_iff_ne_zero.mpr hU) b k
      (zero_ne_one : (0 : ι → ℂ) ≠ 1)

#print axioms cut_ne_bot
#print axioms two_samples
end Q484.QuantTheta


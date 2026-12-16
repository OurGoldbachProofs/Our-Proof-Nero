import Q484.Scales.TensorScale

namespace Q484.CompareFull
open Q484.Scales Filter Asymptotics

/-- The same exceptional proportion works for all fixed real powers
in the initial error hypothesis of orbitEstimate. -/
theorem initialGrid {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) (k : ℕ) (b : ℝ) :
    (fun i => (gridZ (M i))⁻¹) =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b)) := by
  have hu : ∀ᶠ i in atTop, 0 < (auxU k (M i) : ℝ) :=
    (hm.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi
  have h := exp_little (F := fun i => (auxU k (M i) : ℝ))
    (G := fun i => smoothR (M i)) hu (smooth_top.comp hm)
    ((U_log k).comp_tendsto hm) b (show (0:ℝ) < 1/4 by norm_num)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hu, h.def hε] with i hi hs
  have hz : 0 < gridZ (M i) := Real.rpow_pos_of_pos (smoothR_pos _) _
  have hp := Real.rpow_pos_of_pos hi b
  change ‖(auxU k (M i):ℝ)^b‖ ≤ ε * ‖gridZ (M i)‖ at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hz] at hs
  rw [Real.rpow_neg hi.le, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hz), abs_of_pos (inv_pos.mpr hp),
    ← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_eq_div, div_le_iff₀ hz]
  exact hs

theorem initialGridRank {m r d : ℕ} (hrZ : (r:ℝ) ≤ (d:ℝ) / gridZ m) :
    (r:ℝ) ≤ (gridZ m)⁻¹ * (d:ℝ) := by
  rwa [inv_mul_eq_div]

end Q484.CompareFull

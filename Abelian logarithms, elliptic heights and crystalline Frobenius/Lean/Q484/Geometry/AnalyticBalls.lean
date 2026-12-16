import Mathlib

namespace Q484.Geometry

open Filter Topology

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [IsUltrametricDist V]

theorem analytic_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : E → V} (ha : AnalyticAt 𝕜 f 0) (h0 : f 0 = 0)
    (hd : ∀ z : E, ‖fderiv 𝕜 f 0 z‖ ≤ ‖z‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : E, ‖z‖ < ε → ‖f z‖ ≤ ‖z‖ := by
  have h := ha.differentiableAt.hasFDerivAt.isLittleO.def (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨ε, he, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, he, fun z hz => ?_⟩
  have hr := @hb z (by simpa using hz)
  simp only [h0, sub_zero, one_mul] at hr
  have ht := IsUltrametricDist.dist_triangle_max (f z) (fderiv 𝕜 f 0 z) 0
  rw [dist_zero_right, dist_zero_right, dist_eq_norm_sub] at ht
  exact ht.trans (max_le hr (hd z))

theorem analytic_balls {F : V × V → V} {I : V → V}
    (ha : AnalyticAt 𝕜 F 0) (h0 : F 0 = 0)
    (hd : ∀ z : V × V, fderiv 𝕜 F 0 z = z.1 + z.2)
    (hi : AnalyticAt 𝕜 I 0) (hi0 : I 0 = 0)
    (hid : ∀ z : V, fderiv 𝕜 I 0 z = -z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (∀ x y : V, ‖x‖ < r → ‖y‖ < r → ‖F (x,y)‖ < r) ∧
      (∀ x : V, ‖x‖ < r → ‖I x‖ < r) := by
  obtain ⟨a, ha', hF⟩ := analytic_norm_bound ha h0 (by
    intro z
    rw [hd, Prod.norm_def]
    have ht := IsUltrametricDist.dist_triangle_max (z.1 + z.2) z.2 0
    rw [dist_zero_right, dist_zero_right, dist_eq_norm_sub, add_sub_cancel_right] at ht
    exact ht)
  obtain ⟨b, hb', hI⟩ := analytic_norm_bound hi hi0 (by intro z; rw [hid, norm_neg])
  refine ⟨min a b, lt_min ha' hb', fun r _ hr => ⟨?_, ?_⟩⟩
  · intro x y hx hy
    have hz : ‖(x,y)‖ < r := max_lt hx hy
    exact (hF _ (hz.trans_le (hr.trans (min_le_left _ _)))).trans_lt hz
  · intro x hx
    exact (hI _ (hx.trans_le (hr.trans (min_le_right _ _)))).trans_lt hx

end Q484.Geometry

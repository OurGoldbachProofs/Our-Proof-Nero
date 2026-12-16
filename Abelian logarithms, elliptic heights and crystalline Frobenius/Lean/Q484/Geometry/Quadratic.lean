import Mathlib

open Filter Topology

namespace Q484.Geometry

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The two-point analytic remainder restricted to the second point zero.
No archimedean mean value theorem is needed. -/
theorem analytic_add_quadratic {F : V × V → V}
    (ha : AnalyticAt 𝕜 F 0) (h0 : F 0 = 0)
    (hd : ∀ z : V × V, fderiv 𝕜 F 0 z = z.1 + z.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : V × V in 𝓝 0,
      ‖F z - (z.1 + z.2)‖ ≤ C * (max ‖z.1‖ ‖z.2‖) ^ 2 := by
  obtain ⟨p, hp⟩ := ha
  have ht : Tendsto (fun z : V × V => (z, (0 : V × V))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨C, hC, hb⟩ :=
    (hp.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto ht).exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with z hz
  have hlin : (p 1) (fun _ => z) = z.1 + z.2 := by
    rw [← hd, hp.hasFDerivAt.fderiv]
    rfl
  change ‖F z - F 0 - (p 1) (fun _ => z - 0)‖ ≤
    C * ‖‖(z, (0 : V × V)) - (0, 0)‖ * ‖z - 0‖‖ at hz
  simpa [h0, hlin, Prod.norm_def, pow_two, Prod.mk_sub_mk] using hz

end Q484.Geometry

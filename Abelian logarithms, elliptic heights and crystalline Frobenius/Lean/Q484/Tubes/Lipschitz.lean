import Mathlib

namespace Q484.Tubes
open Filter
open scoped Topology NNReal

/-- Local smooth frames give a uniform Lipschitz bound including at zeros. -/
theorem lipschitzOn_factor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (f : E → ℝ)
    (hf : ∀ x ∈ K, ∃ (g : E → ℝ) (h : E → ℂ),
      ContDiffAt ℝ 1 g x ∧ ContDiffAt ℝ 1 h x ∧
      ∀ᶠ y in 𝓝 x, f y = g y * ‖h y‖) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨g, h, hg, hh, he⟩ := hf x hx
  obtain ⟨A, U, hU, hA⟩ := hg.exists_lipschitzOnWith
  obtain ⟨B, V, hV, hB⟩ := hh.exists_lipschitzOnWith
  have hu : ∀ᶠ y in 𝓝 x, ‖g y‖ < ‖g x‖ + 1 :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hv : ∀ᶠ y in 𝓝 x, ‖h y‖ < ‖h x‖ + 1 :=
    hh.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨⟨(‖g x‖ + 1) * B + A * (‖h x‖ + 1), by positivity⟩,
    {y | y ∈ U ∧ y ∈ V ∧ f y = g y * ‖h y‖ ∧ ‖g y‖ < ‖g x‖ + 1 ∧
      ‖h y‖ < ‖h x‖ + 1}, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds
      (inter_mem hU (inter_mem hV (he.and (hu.and hv))))
  apply LipschitzOnWith.of_dist_le_mul
  rintro y ⟨yu, yv, ey, gy, _⟩ z ⟨zu, zv, ez, _, hz⟩
  have ha := hA.dist_le_mul y yu z zu
  have hb := hB.dist_le_mul y yv z zv
  rw [dist_eq_norm] at ha hb
  rw [dist_eq_norm, ey, ez, show g y * ‖h y‖ - g z * ‖h z‖ =
      g y * (‖h y‖ - ‖h z‖) + (g y - g z) * ‖h z‖ by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_norm, Real.norm_eq_abs (‖h y‖ - ‖h z‖)]
  have hdiff := (abs_norm_sub_norm_le (h y) (h z)).trans hb
  calc
    _ ≤ (‖g x‖ + 1) * (B * dist y z) + (A * dist y z) * (‖h x‖ + 1) :=
      add_le_add (mul_le_mul gy.le hdiff (abs_nonneg _) (by positivity))
        (mul_le_mul ha hz.le (norm_nonneg _) (by positivity))
    _ = _ := by
      change _ = ((‖g x‖ + 1) * (B : ℝ) + (A : ℝ) * (‖h x‖ + 1)) * dist y z
      ring

end Q484.Tubes



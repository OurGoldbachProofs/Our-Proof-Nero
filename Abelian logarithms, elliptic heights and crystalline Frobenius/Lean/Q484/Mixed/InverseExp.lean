import Mathlib

namespace Q484.Mixed
open Filter Topology NormedSpace
open scoped NNReal ENNReal

variable (p : ℕ) [hp : Fact p.Prime] (F : Type*) [NontriviallyNormedField F]
  [CharZero F] [CompleteSpace F] [alg : NormedAlgebra ℚ_[p] F]

include hp alg in
theorem padic_exp_radius_pos : 0 < (expSeries F F).radius := by
  have hp0 : 0 < p := hp.out.pos
  have hpr : (p : ℝ) ≠ 0 := by positivity
  let r : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hr : 0 < (r : ℝ≥0∞) := by unfold r; positivity
  refine hr.trans_le ((expSeries F F).le_radius_of_bound 1 ?_)
  intro n
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm]
  have he : ‖(n.factorial : F)‖ = ‖(n.factorial : ℚ_[p])‖ := by
    simpa only [map_natCast] using (norm_algebraMap' F (n.factorial : ℚ_[p]))
  have hb : ‖(n.factorial : F)⁻¹‖ ≤ (p : ℝ) ^ n := by
    rw [norm_inv, he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
      Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (padicValNat_factorial_le p n)
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg r.property n)).trans ?_
  simp [r, ← mul_pow, hpr]

include hp alg in
theorem padic_exp_continuousAt : ContinuousAt (NormedSpace.exp : F → F) 0 :=
  (hasStrictFDerivAt_exp_zero_of_radius_pos (padic_exp_radius_pos p F)).continuousAt

include hp alg in
theorem padic_exp_local_inverse :
    ∃ U : Set F, U ∈ 𝓝 0 ∧ Set.InjOn NormedSpace.exp U ∧
      ∀ V ∈ 𝓝 (0 : F), NormedSpace.exp '' V ∈ 𝓝 (1 : F) := by
  let i := ContinuousLinearEquiv.refl F F
  have h : HasStrictFDerivAt NormedSpace.exp (i : F →L[F] F) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos (padic_exp_radius_pos p F)
  let e := h.toOpenPartialHomeomorph NormedSpace.exp
  refine ⟨e.source, e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    e.injOn, ?_⟩
  intro V hV
  have hm : Filter.map (NormedSpace.exp : F → F) (𝓝 0) = 𝓝 1 := by
    simpa only [NormedSpace.exp_zero] using h.map_nhds_eq_of_equiv
  rw [← hm]
  exact Filter.image_mem_map hV

end Q484.Mixed


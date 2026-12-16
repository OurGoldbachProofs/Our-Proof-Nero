import Q484.Spectral.LatticeSnapFlux

namespace Q484.Spectral
open MeasureTheory Finset

theorem latticeFluxIntegrable {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {I : Type*} [Fintype I] {r : ℕ}
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (R : ℕ)
    (sites : I → Finset (Fin r)) (bits : I → ℝ)
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (hg : ∀ v, Integrable (fun d => g d v) μ)
    (i : I → D → Fin r) (hi : ∀ e, Measurable (i e)) (δ : ℝ) :
    Integrable (fun d => ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e) μ := by
  classical
  refine integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun e _ => ?_
  let F := fun (t : Fin r) (d : D) => ∑ j ∈ (sites e).erase t,
    ∑ y ∈ freeChecks R (sites e) j,
      g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e
  have hf (t : Fin r) : Integrable (F t) μ := by
    unfold F
    exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun y _ => (hg _).mul_const _
  have h : Integrable (fun d => ∑ t : Fin r,
      (i e ⁻¹' {t}).indicator (F t) d) μ :=
    integrable_finsetSum _ fun t _ =>
      (hf t).indicator ((hi e) (measurableSet_singleton t))
  refine h.congr (Filter.Eventually.of_forall fun d => ?_)
  change (∑ t : Fin r, (i e ⁻¹' {t}).indicator (F t) d) = F (i e d) d
  simp [Set.indicator, eq_comm]

end Q484.Spectral

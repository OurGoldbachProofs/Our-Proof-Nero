import Q484.Spectral.Flux

open MeasureTheory

namespace Q484.Spectral

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}

theorem integral_antipodal_zero (a : D → D) (ha : MeasurePreserving a μ μ)
    (f : D → ℝ) (hf : Integrable f μ) (hodd : ∀ d, f (a d) = -f d) :
    (∫ d, f d ∂μ) = 0 := by
  have hm : AEStronglyMeasurable f (μ.map a) := by
    rw [ha.map_eq]
    exact hf.aestronglyMeasurable
  have h := integral_map ha.measurable.aemeasurable hm
  rw [ha.map_eq] at h
  simp only [hodd, integral_neg] at h
  linarith

/- Appendix B, lines 5165–5171. Directions may include ties, with
any choice of a maximizing port. The normalization of circular measure
enters only when evaluating the support integral as a half-perimeter. -/
theorem integrated_free_flux {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : Fin r → V) (origin : V) (R : ℕ) (sites : Finset (Fin r))
    (hne : sites.Nonempty) (bits : ℝ)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (g : D → V →ₗ[ℝ] ℝ) (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : Integrable (fun d => sites.sup' hne (fun j => g d (x j))) μ)
    (i : D → Fin r) (hi : ∀ d, i d ∈ sites)
    (hmax : ∀ d, ∀ j ∈ sites, g d (x j) ≤ g d (x (i d))) :
    (∫ d, ∑ j ∈ sites.erase (i d), ∑ y ∈ freeChecks R sites j,
      g d (latticePoint x origin y) / R * bits ∂μ) =
    (R : ℝ) ^ r / R * bits * ∫ d, sites.sup' hne (fun j => g d (x j)) ∂μ := by
  let f := fun d => g d (inputRemainder x origin R sites) / R * bits
  have hf : Integrable f μ := ((hg _).div_const _).mul_const _
  have hz : (∫ d, f d ∂μ) = 0 := by
    apply integral_antipodal_zero a ha f hf
    intro d
    simp only [f, hanti, neg_div, neg_mul]
  calc
    _ = ∫ d, f d + (R : ℝ) ^ r / R * bits *
        sites.sup' hne (fun j => g d (x j)) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d =>
        free_flux_max x origin R sites (i d) (hi d) (g d) (hmax d) bits
    _ = _ := by rw [integral_add hf (hs.const_mul _), hz, zero_add, integral_const_mul]

end Q484.Spectral

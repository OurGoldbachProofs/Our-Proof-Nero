import Q484.Arch.ComplexExponential
import Q484.Geometry.AmbientCoord

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

set_option maxHeartbeats 1800000

theorem complexExponential.coordinate (h : complexExponential E exp)
    (C : E.parameters (Fin n))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (ht : ∀ x, t x = chartDerivative (baseChart ℂ C) x) (i : Fin n) :
    let f := fun z => E.ambientCoord C (exp (t.symm z)) i
    AnalyticAt ℂ f 0 ∧ HasFDerivAt f (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ) 0 := by
  intro f
  obtain ⟨g, hg, he, hd⟩ := h.chart t C i
  have eq : g =ᶠ[𝓝 0] f := by
    filter_upwards [he] with z hz
    obtain ⟨hm, hv⟩ := hz
    simpa only [f, VectorExtension.ambientCoord, dite_eq_left hm] using hv
  have de : fderiv ℂ g 0 = (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hd]
    exact congrFun ((ht (t.symm v)).symm.trans (t.apply_symm_apply v)) i
  refine ⟨hg.congr eq, ?_⟩
  rw [← de]
  exact hg.differentiableAt.hasFDerivAt.congr_of_eventuallyEq eq.symm

end Q484.Arch

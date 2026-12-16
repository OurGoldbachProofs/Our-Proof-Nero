import Q484.Criterion.SelectedSection
import Q484.Stopping.SectionComplex

namespace Q484.Criterion
open Q484.Main Q484.Readout Q484.Stopping Module

theorem rational_section_rank {σ : Type} [Fintype σ] {k : ℕ}
    (F : Set ((Fin k → σ) → ℤ)) (c : (Fin k → σ) → ℚ)
    (hs : equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap <
      equationSpace ℂ F) :
    finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) :
      Submodule ℚ ((Fin k → σ) → ℚ)) < finrank ℚ (equationSpace ℚ F) := by
  apply section_dimension_complex F (rationalFunctional ℚ c)
    (continuousRationalFunctional ℂ c).toLinearMap
  · intro x hx
    change (∑ w, (c w : ℂ) * (x w : ℂ)) = 0
    have h : ∑ w, c w * x w = 0 := by
      simpa [rationalFunctional] using hx
    exact_mod_cast h
  · by_contra! hall
    apply hs.not_ge
    exact le_inf le_rfl fun x hx => LinearMap.mem_ker.mpr (hall x hx)

end Q484.Criterion

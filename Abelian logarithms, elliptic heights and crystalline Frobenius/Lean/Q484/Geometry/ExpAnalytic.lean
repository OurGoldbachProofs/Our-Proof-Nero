import Mathlib

namespace Q484.Geometry

/-- Apply to the composite of an exponential map with local parameters.
Only analyticity and the normalization on coordinate axes are needed. -/
theorem strictFDerivAt_of_axes {K : Type*} [NontriviallyNormedField K] {d : ℕ}
    (g : (Fin d → K) → (Fin d → K)) (hg : AnalyticAt K g 0)
    (axes : ∀ i : Fin d, HasDerivAt (fun z : K => g (Pi.single i z))
      (Pi.single i 1) 0) :
    HasStrictFDerivAt g (ContinuousLinearMap.id K (Fin d → K)) 0 := by
  have he : fderiv K g 0 = ContinuousLinearMap.id K (Fin d → K) := by
    apply ContinuousLinearMap.coe_injective
    change (fderiv K g 0).toLinearMap = LinearMap.id
    apply (Pi.basisFun K (Fin d)).ext
    intro i
    rw [Pi.basisFun_apply]
    have hline : HasDerivAt (fun z : K => Pi.single i z : K → Fin d → K)
        (Pi.single i 1) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' (0 : K)
      · simpa [Pi.single_eq_of_ne h] using hasDerivAt_const (0 : K) (0 : K)
    have hd : HasFDerivAt g (fderiv K g 0) (Pi.single i 0) := by
      simpa using hg.differentiableAt.hasFDerivAt
    exact (hd.comp_hasDerivAt (0 : K) hline).unique (axes i)
  exact he ▸ hg.hasStrictFDerivAt

end Q484.Geometry

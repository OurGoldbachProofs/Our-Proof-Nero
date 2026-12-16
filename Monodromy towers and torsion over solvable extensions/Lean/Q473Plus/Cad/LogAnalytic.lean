import Q473Plus.Cad.MatrixLog

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A : Type*} [NontriviallyNormedField k] [CharZero k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A]

theorem analytic_matrixLog (hr : 0 < (expSeries k A).radius) :
    AnalyticAt k (matrixLog hr) (1 : A) := by
  let R := (exp_strict hr).toOpenPartialHomeomorph exp
  have h0 : (0 : A) ∈ R.source := (exp_strict hr).mem_toOpenPartialHomeomorph_source
  have h := hasFPowerSeriesAt_exp_zero_of_radius_pos hr
  have he : R 0 = 1 := exp_zero
  rw [← he]
  refine (R.hasFPowerSeriesAt_symm h0 h (i := ContinuousLinearEquiv.refl k A) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 k A A).injective
  exact (h.hasFDerivAt.unique (exp_strict hr).hasFDerivAt).trans
    ((continuousMultilinearCurryFin1 k A A).apply_symm_apply
      ((ContinuousLinearEquiv.refl k A) : A →L[k] A)).symm

end Q473Plus.Cad

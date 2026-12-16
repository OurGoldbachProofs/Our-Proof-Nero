import Mathlib

namespace Q484.Geometry

/-- The additive complex exponential is open by the Baire open mapping theorem. -/
theorem complexExp_isOpenMap {n : ℕ} {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    (exp : (Fin n → ℂ) →+ G) (hc : Continuous exp) (hs : Function.Surjective exp) :
    IsOpenMap exp :=
  exp.isOpenMap_of_sigmaCompact hs hc

end Q484.Geometry

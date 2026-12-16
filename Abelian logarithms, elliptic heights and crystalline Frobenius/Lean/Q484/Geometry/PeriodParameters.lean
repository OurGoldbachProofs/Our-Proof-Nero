import Q484.Geometry.BasisChart
import Q484.TangentBase.Basis

open Q484.TangentBase
namespace Q484.Geometry

/-- A complex linear parametrization fixes the number of regular parameters over K. -/
theorem periodParameters {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) :
    ∃ C : E.parameters (Fin n), E.goodParameters C := by
  have := E.tangent_finite
  obtain ⟨C, good, _⟩ := E.basisChart (Module.finBasis K (lieSpace E.total E.origin))
  have hn : n = Module.finrank K (lieSpace E.total E.origin) := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (P.trans (baseCoordinates ℂ C good)).finrank_eq
  rw [hn]
  exact ⟨C, good⟩

end Q484.Geometry

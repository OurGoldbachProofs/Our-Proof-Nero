import Q484.Projection.VeroneseCoordinates

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.Projection.Veronese

open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem factor_chart {ι F : Type} [Field F] {T : Scheme.{0}}
    (u : T ⟶ space ι F) (i : ι) (hi : u ⁻¹ᵁ U F i = ⊤) :
    ∃ t : T ⟶ (U F i).toScheme, t ≫ (U F i).ι = u := by
  have h : Set.range u ⊆ Set.range (U F i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ U F i
    rw [hi]
    exact Set.mem_univ x
  exact ⟨IsOpenImmersion.lift (U F i).ι u h, IsOpenImmersion.lift_fac _ _ h⟩

end Q484.Projection.Veronese

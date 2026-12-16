import Q484.Projection.TorsorSection

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {V : A.variety.left.Opens}

theorem total_affine_basic (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V)) :
    IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) := by
  have := affineProjection E
  exact (hV.basicOpen δ).preimage E.projection.left

theorem total_affine (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V))
    (s : V.toScheme ⟶ E.total.left) (_hs : s ≫ E.projection.left = V.ι) :
    IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) :=
  total_affine_basic E hV δ

end Q484.Projection

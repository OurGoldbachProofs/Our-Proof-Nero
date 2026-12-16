import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Projection

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem total_orbit (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (V : A.variety.left.Opens) (hV : Dense (V : Set A.variety.left)) :
    ∃ n : ℤ, pointSupport E.total (n • R).toMul ∈ E.projection.left ⁻¹ᵁ V := by
  have : Nonempty A.variety.left :=
    ⟨pointSupport A.variety (E.project (fieldSource K) R).toMul⟩
  obtain ⟨n, hn⟩ := hdense.exists_mem_open V.isOpen hV.nonempty
  refine ⟨n, ?_⟩
  change pointSupport A.variety (E.project (fieldSource K) (n • R)).toMul ∈ V
  rw [map_zsmul]
  exact hn

end Q484.Projection

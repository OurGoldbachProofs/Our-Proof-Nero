import Q484.Geometry.SpecFromPoint
import Q484.Geometry.Statement

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

/-- The origin gives a complex point on any affine chart containing it. -/
theorem originChartPoint {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)
    (V : A.variety.left.Opens) (hV : IsAffineOpen V) [Algebra K Γ(A.variety.left, V)]
    (hbase : hV.isoSpec.inv ≫ V.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, V))))
    (h0 : pointSupport A.variety A.origin ∈ V) :
    Nonempty (Γ(A.variety.left, V) →ₐ[K] ℂ) := by
  have hb : hV.fromSpec ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, V))) :=
    (Category.assoc _ _ _).trans hbase
  let x := fieldPointArrow K ℂ ≫ A.origin
  have hx : x.left (⊥ : PrimeSpectrum ℂ) ∈ V := by
    change A.origin.left (fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ)) ∈ V
    rw [show fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ) = (⊥ : PrimeSpectrum K) from
      Subsingleton.elim _ _]
    exact h0
  obtain ⟨φ, _⟩ := exists_specFamily_of_point A.variety V hV hb x hx
  exact ⟨φ⟩

end Q484.Geometry.AbelianVariety

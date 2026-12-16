import Q484.Tubes.ProjectivePull
import Q484.Geometry.Lift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Tubes
open Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Every nonempty coordinate open on the base is met by a complex point
of the vector extension. -/
theorem projective_witness {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {Idx : Type} (E : VectorExtension A)
    (e : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : e ⁻¹ᵁ U K i ≠ ⊥) :
    ∃ p : fieldRows E.total ℂ, Main.inChart (projectPoint E e p) i := by
  let V : E.total.left.Opens := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)
  obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hi
  obtain ⟨b, rfl⟩ := E.projection.left.surjective a
  have hs : Surjective (V.ι ≫ E.total.hom) := by
    constructor
    intro z
    exact ⟨⟨b, ha⟩, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩
  obtain ⟨q, hq⟩ := lift_geometric_point (V.ι ≫ E.total.hom) (fieldSpecMap K ℂ)
  have hw : (q ≫ V.ι) ≫ E.total.hom = fieldSpecMap K ℂ := by
    rwa [Category.assoc]
  refine ⟨Additive.ofMul (Over.homMk (q ≫ V.ι) hw), ?_⟩
  exact (q (⊥ : PrimeSpectrum ℂ)).property

end Q484.Tubes



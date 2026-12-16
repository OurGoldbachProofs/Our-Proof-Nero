import Q484.Projection.TotalDifference
import Q484.Geometry.ChartLiftPoint

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Projection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2300000

theorem sectionLiftPoint {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U)
    (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))))
    (δ : Γ(A.variety.left, U)) (s : U.toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = U.ι)
    (a : Over.mk (fieldSpecMap K L) ⟶ E.total)
    (ha : a.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (hx : (a ≫ E.projection).left (⊥ : PrimeSpectrum L) ∈ U) :
    Additive.ofMul (totalBasePoint E δ a ha ≫ restrictedSection E δ s hs) =
      E.chartLiftPoint hU hbase s hs (ambientEval U (a ≫ E.projection) hx) := by
  let φ := ambientEval U (a ≫ E.projection) hx
  have he : (totalBasePoint E δ a ha).left ≫
      A.variety.left.homOfLE (A.variety.left.basicOpen_le δ) =
      (specFamily φ).left ≫ hU.isoSpec.inv := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Category.assoc]
    exact (congrArg (fun t : Over.mk (fieldSpecMap K L) ⟶ A.variety => t.left)
      (totalBasePoint_projection E δ a ha)).trans
        (ambientEval_fromSpec U (a ≫ E.projection) hx hU).symm
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  change (totalBasePoint E δ a ha).left ≫
    A.variety.left.homOfLE (A.variety.left.basicOpen_le δ) ≫ s =
      (specFamily φ).left ≫ hU.isoSpec.inv ≫ s
  rw [← Category.assoc, he, Category.assoc]

end Q484.Readout

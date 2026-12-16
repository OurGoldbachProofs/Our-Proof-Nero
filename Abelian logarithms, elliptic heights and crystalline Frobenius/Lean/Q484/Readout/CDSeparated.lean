import Q484.Mixed.ProductScheme

open CategoryTheory AlgebraicGeometry
open Q484.Mixed Q484.Geometry
namespace Q484.Readout
variable {K : Type} [Field K] (A : AbelianVariety K)

theorem productScheme_isSeparated : IsSeparated (productScheme A Unit).hom := by
  let Y := schemeTorus K Unit
  have : IsSeparated Y.hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap K (torusRing K Unit))))
    infer_instance
  have e : (productScheme A Unit).hom =
      (Over.prodLeftIsoPullback A.variety Y).hom ≫
        Limits.pullback.fst A.variety.hom Y.hom ≫ A.variety.hom := by
    rw [← Category.assoc]
    rw [Over.prodLeftIsoPullback_hom_fst, Over.w]
  rw [e]
  infer_instance

end Q484.Readout

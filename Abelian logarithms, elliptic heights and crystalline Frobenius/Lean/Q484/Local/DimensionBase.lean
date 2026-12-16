import Q484.Geometry.Abelian
import Q484.Local.ImageDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Local

variable {K : Type} [Field K] (A : Over (Spec (.of K)))
    (L : Type) [Field L] [Algebra K L] [halg : Algebra.IsAlgebraic K L]

include halg in
theorem algebraicProjectionClosedSurjective :
    IsClosedMap (pullback.fst A.hom (fieldSpecMap K L)) ∧
    Function.Surjective (pullback.fst A.hom (fieldSpecMap K L)) := by
  have : IsIntegralHom (fieldSpecMap K L) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    rw [IsIntegralHom.SpecMap_iff]
    exact fun z => Algebra.IsIntegral.isIntegral z
  have : Surjective (fieldSpecMap K L) := by
    refine (show Flat (fieldSpecMap K L) ∧ Surjective (fieldSpecMap K L) from ?_).2
    apply (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (algebraMap K L))).mpr
    change (algebraMap K L).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ⟨(pullback.fst A.hom (fieldSpecMap K L)).isClosedMap,
    (pullback.fst A.hom (fieldSpecMap K L)).surjective⟩

include halg in
theorem dimension_le_algebraicBase :
    topologicalKrullDim A.left ≤
      topologicalKrullDim ↥(pullback A.hom (fieldSpecMap K L) : Scheme.{0}) := by
  obtain ⟨hc, hs⟩ := algebraicProjectionClosedSurjective A L
  exact closedSurjectionDimension _ (pullback.fst A.hom (fieldSpecMap K L)).continuous hc hs

theorem abelianDimension_le_geometric (B : AbelianVariety K) :
    topologicalKrullDim B.variety.left ≤ topologicalKrullDim
      ↥(pullback B.variety.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}) :=
  dimension_le_algebraicBase B.variety (AlgebraicClosure K)

end Q484.Local


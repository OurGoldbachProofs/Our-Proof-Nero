import Q484.Rank.BaseReduced
import Q484.Rank.ReducedField

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

theorem doubleBase_reduced (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] :
    AlgebraicGeometry.IsReduced (pullback (pullback.fst A.variety.hom (fieldSpecMap ℚ K))
      (pullback.fst A.variety.hom (fieldSpecMap ℚ K))) := by
  letI : AlgebraicGeometry.IsReduced (pullback A.variety.hom (fieldSpecMap ℚ K)) :=
    baseOver_reduced A K
  letI := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  letI := reduced_field_pullback
    (pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ A.variety.hom) K
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso A.variety.hom
    (fieldSpecMap ℚ K) (pullback.fst A.variety.hom (fieldSpecMap ℚ K))).hom

end Q484.Rank

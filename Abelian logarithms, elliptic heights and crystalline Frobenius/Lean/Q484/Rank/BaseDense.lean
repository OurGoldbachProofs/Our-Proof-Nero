import Q484.Rank.BaseSupport
import Q484.Geometry.ClosedPoint
import Q484.Geometry.ClosedDense

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem baseSupport_of_closed
    (z : ↥(pullback A.variety.hom (fieldSpecMap ℚ K) : Scheme))
    (hz : IsClosed {z}) : z ∈ Set.range (baseSupport A K) := by
  let B := Over.mk (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
    infer_instance
  obtain ⟨q, hq⟩ := exists_point_of_closed B z hz
  have hw : q.left ≫ pullback.snd A.variety.hom (fieldSpecMap ℚ K) = 𝟙 _ := Over.w q
  have hc : (q.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K)) ≫
      A.variety.hom = fieldSpecMap ℚ K := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.id_comp]
  let x : A.pointsOver K := Additive.ofMul
    (Over.homMk (q.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K)) hc)
  have he : baseLift A K x = q.left := by
    apply pullback.hom_ext
    · rw [baseLift_fst]
      rfl
    · rw [baseLift_snd]
      exact hw.symm
  refine ⟨x, ?_⟩
  unfold baseSupport
  rw [he]
  exact hq

set_option backward.isDefEq.respectTransparency false in
theorem baseSupport_dense : DenseRange (baseSupport A K) := by
  let B := Over.mk (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
    infer_instance
  exact (dense_closedPoints_over_field B).mono (fun z hz => baseSupport_of_closed A K z hz)

end Q484.Rank

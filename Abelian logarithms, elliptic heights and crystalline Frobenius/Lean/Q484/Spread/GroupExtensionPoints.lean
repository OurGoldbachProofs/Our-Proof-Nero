import Q484.Spread.Group

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S T : Scheme} (f : T ⟶ S)

theorem baseChangeSquare {X Y : Over S} (p : X ⟶ Y) :
    IsPullback ((Over.pullback f).map p).left (pullback.fst X.hom f)
      (pullback.fst Y.hom f) p.left := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback Y.hom f).flip
  · have h : ((Over.pullback f).map p).left ≫ pullback.snd Y.hom f =
        pullback.snd X.hom f := Over.w _
    rw [h, Over.w]
    exact (IsPullback.of_hasPullback X.hom f).flip
  · exact pullback.lift_fst _ _ _

def baseChangePoints (X : Over S) [GrpObj X] (U : Over T) :
    schemePoints X ((Over.map f).obj U) ≃+ schemePoints ((Over.pullback f).obj X) U where
  toFun x := Additive.ofMul ((Over.mapPullbackAdj f).homEquiv U X x.toMul)
  invFun x := Additive.ofMul (((Over.mapPullbackAdj f).homEquiv U X).symm x.toMul)
  left_inv x := congrArg Additive.ofMul (((Over.mapPullbackAdj f).homEquiv U X).left_inv x.toMul)
  right_inv x := congrArg Additive.ofMul (((Over.mapPullbackAdj f).homEquiv U X).right_inv x.toMul)
  map_add' x y := by
    apply congrArg Additive.ofMul
    change (Over.mapPullbackAdj f).homEquiv U X (x.toMul * y.toMul) =
      (Over.mapPullbackAdj f).homEquiv U X x.toMul *
      (Over.mapPullbackAdj f).homEquiv U X y.toMul
    simp only [Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]

theorem baseChangePoints_natural (X : Over S) [GrpObj X] {U V : Over T} (a : U ⟶ V)
    (x : schemePoints X ((Over.map f).obj V)) :
    restrictPoints ((Over.pullback f).obj X) a (baseChangePoints f X V x) =
      baseChangePoints f X U (restrictPoints X ((Over.map f).map a) x) :=
  congrArg Additive.ofMul ((Over.mapPullbackAdj f).homEquiv_naturality_left a x.toMul).symm

theorem baseChangePoints_project {X Y : Over S} [GrpObj X] [GrpObj Y] (p : X ⟶ Y)
    (U : Over T) (x : schemePoints ((Over.pullback f).obj X) U) :
    (baseChangePoints f Y U).symm (Additive.ofMul (x.toMul ≫ (Over.pullback f).map p)) =
      Additive.ofMul (((baseChangePoints f X U).symm x).toMul ≫ p) :=
  congrArg Additive.ofMul ((Over.mapPullbackAdj f).homEquiv_naturality_right_symm x.toMul p)

end
end Q484.Spread

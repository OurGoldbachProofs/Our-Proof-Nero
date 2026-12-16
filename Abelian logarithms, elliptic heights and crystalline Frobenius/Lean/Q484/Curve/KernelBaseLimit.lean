import Q484.Curve.SchemeKernel
import Q484.TangentBase.Group
import Q484.Geometry.MonHom
import Q484.Spread.KernelSquare

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 35000

variable {K : Type} [Field K] {W E : Over (Spec (.of K))} [GrpObj W] [GrpObj E] [IsCommMonObj E]
  (f : W ⟶ E) [IsMonHom f] (L : Type) [Field L] [Algebra K L]
  {T : Over (Spec (.of L))}

abbrev kernelBaseι : ambientBase (schemeKernel f) L ⟶ ambientBase W L :=
  (Over.pullback (fieldSpecMap K L)).map (schemeKernelι f)

theorem kernelBase_square :
    IsPullback (kernelBaseι f L)
      ((Over.pullback (fieldSpecMap K L)).map (pullback.snd f (1 : fieldSource K ⟶ E)))
      ((Over.pullback (fieldSpecMap K L)).map f)
      ((Over.pullback (fieldSpecMap K L)).map (1 : fieldSource K ⟶ E)) :=
  (IsPullback.of_hasPullback f (1 : fieldSource K ⟶ E)).map
    (Over.pullback (fieldSpecMap K L))

theorem kernelBase_comp :
    kernelBaseι f L ≫ (Over.pullback (fieldSpecMap K L)).map f =
      (1 : ambientBase (schemeKernel f) L ⟶ ambientBase E L) := by
  rw [(kernelBase_square f L).w, Functor.map_one, MonObj.comp_one]

theorem kernelBase_ext {u v : T ⟶ ambientBase (schemeKernel f) L}
    (hu : u ≫ kernelBaseι f L = v ≫ kernelBaseι f L) : u = v := by
  apply (kernelBase_square f L).hom_ext hu
  apply ((Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv T (fieldSource K)).symm.injective
  exact Q484.Spread.source_unique _ _

variable (g : T ⟶ ambientBase W L)
  (h : g ≫ (Over.pullback (fieldSpecMap K L)).map f = (1 : T ⟶ ambientBase E L))

def kernelBaseLift : T ⟶ ambientBase (schemeKernel f) L :=
  (kernelBase_square f L).lift g
    ((Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv T (fieldSource K)
      (Q484.Spread.sourceArrow _))
    (by rw [h, Functor.map_one, MonObj.comp_one])

@[simp] theorem kernelBaseLift_ι : kernelBaseLift f L g h ≫ kernelBaseι f L = g := by
  unfold kernelBaseLift
  rw [IsPullback.lift_fst]

end
end Q484.Curve

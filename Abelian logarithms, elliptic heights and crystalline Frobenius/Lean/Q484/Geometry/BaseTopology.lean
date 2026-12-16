import Q484.Geometry.BaseForward
import Q484.Geometry.BaseForget
import Q484.Geometry.AmbientOperations
import Q484.TangentBase.Group

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    (L : Type) [NontriviallyNormedField L] [Algebra K L]

def ambientAddEquiv :
    schemePoints A (Over.mk (fieldSpecMap K L)) ≃+
      schemePoints (ambientBase A L) (fieldSource L) where
  toFun x := Additive.ofMul (ambientBasePoint x.toMul)
  invFun y := Additive.ofMul (ambientForgetPoint y.toMul)
  left_inv x := congrArg Additive.ofMul ((ambientPointEquiv A L).left_inv x.toMul)
  right_inv y := congrArg Additive.ofMul ((ambientPointEquiv A L).right_inv y.toMul)
  map_add' x y := congrArg Additive.ofMul (ambientBasePoint_mul x.toMul y.toMul)

attribute [local instance] Q484.Local.pointAnalyticTopology VectorExtension.ambientTopology
  AbelianVariety.ambientTopology

theorem VectorExtension.ambientAddEquiv_continuous {B : AbelianVariety K}
    (E : VectorExtension B) : Continuous (ambientAddEquiv E.total L) :=
  ambientBasePoint_continuous E.total L

theorem VectorExtension.ambientAddEquiv_symm_continuous {B : AbelianVariety K}
    (E : VectorExtension B) : Continuous (ambientAddEquiv E.total L).symm :=
  ambientForgetPoint_continuous E.total L

theorem AbelianVariety.ambientAddEquiv_continuous (B : AbelianVariety K) :
    Continuous (ambientAddEquiv B.variety L) :=
  ambientBasePoint_continuous B.variety L

theorem AbelianVariety.ambientAddEquiv_symm_continuous (B : AbelianVariety K) :
    Continuous (ambientAddEquiv B.variety L).symm :=
  ambientForgetPoint_continuous B.variety L

end
end Q484.Geometry

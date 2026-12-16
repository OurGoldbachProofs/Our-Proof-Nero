import Q484.Curve.StollDVR
import Q484.Curve.StollDualRing

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
    (x : fieldSource k ⟶ X)
local notation "R" => stollStalk X x
local notation "F" => X.left.functionField

theorem stoll_dual_specialize [Algebra k R] [Algebra k F]
    (D : Derivation k R R) (E : Derivation k F F)
    (h : ∀ r, algebraMap R F (D r) = E (algebraMap R F r)) :
    Spec.map (CommRingCat.ofHom (stollDualMap (algebraMap R F))) ≫
      Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫
        X.left.fromSpecStalk (pointSupport X x) =
    Spec.map (CommRingCat.ofHom (stollDualLift E)) ≫
      X.left.fromSpecStalk (genericPoint X.left) := by
  have cx : closure ({genericPoint X.left} : Set X.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X.left).closure_genericPoint isClosed_univ
  have gx : genericPoint X.left ⤳ pointSupport X x :=
    specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  have eq : CommRingCat.ofHom (stollDualLift D) ≫
      CommRingCat.ofHom (stollDualMap (algebraMap R F)) =
      CommRingCat.ofHom (algebraMap R F) ≫ CommRingCat.ofHom (stollDualLift E) :=
    congrArg (fun f : R →+* DualNumber F => CommRingCat.ofHom f)
      (stollDualLift_natural D E (algebraMap R F) h)
  rw [← Category.assoc, ← Spec.map_comp, eq, Spec.map_comp, Category.assoc]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom (stollDualLift E)) ≫ f)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X.left)
      (x := genericPoint X.left) (y := pointSupport X x) gx)

end
end Q484.Curve

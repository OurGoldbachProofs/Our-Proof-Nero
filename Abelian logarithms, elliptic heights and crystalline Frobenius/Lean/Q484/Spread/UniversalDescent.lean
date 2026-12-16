import Q484.Spread.GaloisHom
import Q484.Spread.GaloisReduced
import Q484.Spread.GaloisInvariant
import Q484.Spread.UniversalReflect
import Q484.Spread.UniversalIso

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {A : AbelianVariety F} {B : AbelianVariety K}
    {U : VectorExtension A} {V : VectorExtension B}

theorem universal_descent (h : (baseChangeExtension K U).universal) : U.universal := by
  have : IsAlgClosure F K := ⟨inferInstance, inferInstance⟩
  have : Smooth U.total.hom := by
    rw [← Over.w U.projection]
    infer_instance
  have := galoisReduced K U.total
  apply universal_of_arrows_descend K U h
  intro W f hf
  exact (galoisHom (X := U.total) (Y := W.total) (K := K) f
    (galoisInvariant U W h f hf.1 hf.2)).exists

theorem universal_on_model
    (M : Model A.variety B.variety) (P : Model U.total V.total)
    [IsMonHom M.overIso.hom] [IsMonHom P.overIso.hom]
    (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
    (hv : V.universal) : U.universal :=
  universal_descent (K := K) (model_universal (U := U) (V := V) M P hK hv)

end Q484.Spread

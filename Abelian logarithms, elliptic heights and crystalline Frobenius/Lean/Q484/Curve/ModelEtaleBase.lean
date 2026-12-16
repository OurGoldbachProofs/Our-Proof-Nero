import Q484.Curve.MixedModel
import Q484.Spread.GroupExtensionPoints

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem model_etale_base {k : Type} [Field k] (F : Type) [Field F] [Algebra k F]
    (B₀ B : AbelianVariety k) (φ : B₀.variety ⟶ B.variety)
    [IsMonHom φ] [hf : IsFinite φ.left] [hs : Surjective φ.left] [he : Etale φ.left] :
    IsMonHom ((Over.pullback (fieldSpecMap k F)).map φ) ∧
    IsFinite ((Over.pullback (fieldSpecMap k F)).map φ).left ∧
    Surjective ((Over.pullback (fieldSpecMap k F)).map φ).left ∧
    Etale ((Over.pullback (fieldSpecMap k F)).map φ).left := by
  have sq := (baseChangeSquare (fieldSpecMap k F) φ).flip
  exact ⟨inferInstance,MorphismProperty.of_isPullback (P := @IsFinite) sq hf,
    MorphismProperty.of_isPullback (P := @Surjective) sq hs,
    MorphismProperty.of_isPullback (P := @Etale) sq he⟩

end Q484.Curve

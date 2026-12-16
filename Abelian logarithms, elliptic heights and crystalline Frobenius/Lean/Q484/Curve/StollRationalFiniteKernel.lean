import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelInclusion
import Q484.Curve.ModelEtaleBase
import Q484.Curve.MixedAction
import Q484.Curve.MordellWeilRanks
import Q484.Rank.PolarKernel
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem stollRationalFiniteKernel (B P : AbelianVariety ℚ)
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [hf : IsFinite φ.left] :
    Finite (mapPoints B P φ).ker := by
  let K := AlgebraicClosure ℚ
  let ψ := (Over.pullback (fieldSpecMap ℚ K)).map φ
  haveI : IsFinite ψ.left := MorphismProperty.of_isPullback (P := @IsFinite)
    (Q484.Spread.baseChangeSquare (fieldSpecMap ℚ K) φ).flip hf
  let j := modelInclusion (modelBaseObject B K) B (modelBaseIso B K)
  let q := mapPoints (modelBaseObject B K) (modelBaseObject P K) ψ
  haveI : Finite q.ker := mapPoints_finite_ker (modelBaseObject B K) (modelBaseObject P K) ψ
  have ker (x : (mapPoints B P φ).ker) : j x.val ∈ q.ker := by
    have he : q (j x.val) = modelInclusion (modelBaseObject P K) P (modelBaseIso P K)
        (mapPoints B P φ x.val) := by
      apply Additive.toMul.injective
      exact modelInclusion_natural (modelBaseObject B K) B (modelBaseIso B K) (modelBaseObject P K) P (modelBaseIso P K) ψ φ
        (by change ψ ≫ 𝟙 _ = 𝟙 _ ≫ ψ; rw [Category.comp_id,Category.id_comp]) x.val
    exact AddMonoidHom.mem_ker.mpr (he.trans (by rw [AddMonoidHom.mem_ker.mp x.property,map_zero]))
  apply Finite.of_injective (fun x : (mapPoints B P φ).ker => (⟨j x.val,ker x⟩ : q.ker))
  intro x y he
  have hv : j x.val = j y.val := congrArg (fun u : q.ker => u.val) he
  have hxy : x.val = y.val := modelInclusion_injective (modelBaseObject B K) B (modelBaseIso B K) hv
  exact Subtype.ext hxy

end Q484.Curve

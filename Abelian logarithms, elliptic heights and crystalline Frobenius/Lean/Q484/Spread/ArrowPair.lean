import Q484.Spread.ArrowPairGraph
import Q484.Spread.KernelTower
import Q484.Spread.LawFactor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {A : AbelianVariety F} {B : AbelianVariety K}
    {X : Over (Spec (.of F))} [GrpObj X] [IsCommMonObj X]

/-- The vector kernel and the projection descend to one finite intermediate
field with the prescribed models of the two groups and of affine space. -/
theorem descendArrowPair [Algebra.IsAlgebraic F K] (V : VectorExtension B)
    (M : Model X V.total) (N : Model A.variety B.variety)
    [IsMonHom M.overIso.hom] [IsMonHom N.overIso.hom] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (M' : Model (baseChange E X) V.total)
        (N' : Model (baseChangeAbelian E A).variety B.variety),
        M'.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj ∧
        N'.proj ≫ pullback.fst A.variety.hom (fieldSpecMap F E) = N.proj ∧
        IsMonHom M'.overIso.hom ∧ IsMonHom N'.overIso.hom ∧
        ∃ (p : baseChange E X ⟶ (baseChangeAbelian E A).variety)
          (k : kernelTest E V.degree ⟶ baseChange E X),
          V.projection.left ≫ N'.proj = M'.proj ≫ p.left ∧
          (kernelArrow V).left ≫ M'.proj = (kernelTestModel E K V.degree).proj ≫ k.left := by
  obtain ⟨E, hE, L, b, hL, hb⟩ := descendPairGraph V M N
  let M' : Model (baseChange E X) V.total := L none
  let N' : Model (baseChange E A.variety) B.variety := L (some true)
  let k : kernelTest E V.degree ⟶ baseChange E X :=
    (kernelTestModel F E V.degree).overIso.hom ≫ b false
  refine ⟨E, hE, M', N', hL none, hL (some true),
    M.factor_isMonHom inferInstance E M' (hL none),
    N.factor_isMonHom inferInstance E N' (hL (some true)), b true, k, hb true, ?_⟩
  exact (hb false).trans
    ((congrArg (fun f => f ≫ (b false).left)
      (kernelTestFactor E V.degree (L (some false)) (hL (some false))).symm).trans
        (Category.assoc _ _ _))

end
end Q484.Spread

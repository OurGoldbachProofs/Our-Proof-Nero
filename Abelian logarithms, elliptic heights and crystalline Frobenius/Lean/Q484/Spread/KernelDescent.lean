import Q484.Spread.KernelAdd
import Q484.Spread.Proper

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {X : Over (Spec (.of F))} [GrpObj X] [IsCommMonObj X]

/-- Descend a vector extension once the total group, projection and vector-kernel
map have simultaneous models. Smoothness, surjectivity, additivity and exactness
of the descended maps follow from the extension over the larger field. -/
def descendExtension (E : VectorExtension B)
    (M : Model X E.total) (N : Model A.variety B.variety)
    [IsMonHom M.overIso.hom] [IsMonHom N.overIso.hom]
    (p : X ⟶ A.variety) (k : kernelTest F E.degree ⟶ X)
    (hp : E.projection.left ≫ N.proj = M.proj ≫ p.left)
    (hk : (kernelArrow E).left ≫ M.proj = (kernelTestModel F K E.degree).proj ≫ k.left) :
    VectorExtension A := by
  letI : LocallyOfFiniteType X.hom := M.descend @LocallyOfFiniteType E.finiteType
  letI : CompactSpace X.left := by
    obtain ⟨R, g, hg⟩ := compactSpace_iff_exists.mp
      (QuasiCompact.compactSpace_of_compactSpace E.total.hom)
    exact compactSpace_iff_exists.mpr ⟨R, g ≫ M.proj, M.surj.comp hg⟩
  letI : QuasiCompact X.hom := HasAffineProperty.iff_of_isAffine.mpr (by infer_instance)
  letI : IsSeparated X.hom := M.separated
  letI : Smooth p.left := M.descend_map N p E.projection hp @Smooth E.smooth
  letI : Surjective p.left := M.descend_map N p E.projection hp @Surjective E.onto
  letI : IsMonHom p := reflectProjection E M N p hp
  exact rebuildExtension k p (reflectKernel E M N p hp (kernelTestModel F K E.degree) k hk)
    (kernelValue_add E M k hk)

end
end Q484.Spread

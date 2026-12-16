import Q484.Geometry.BaseTopology
import Q484.Spread.Connected

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k] (B : AbelianVariety k) (F : Type) [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F]

def modelBaseObject : AbelianVariety F where
  variety := ambientBase B.variety F
  group := ambientBaseGrpObj
  comm := ambientBaseComm
  smooth := by
    change Smooth (pullback.snd B.variety.hom (fieldSpecMap k F))
    infer_instance
  proper := by
    change IsProper (pullback.snd B.variety.hom (fieldSpecMap k F))
    infer_instance
  connected := Q484.Spread.baseChangeConnected F B

theorem modelBaseObject_variety :
    (modelBaseObject B F).variety = ambientBase B.variety F := rfl

def modelBaseIso : (modelBaseObject B F).variety ≅ ambientBase B.variety F := Iso.refl _

instance modelBaseIso_isMonHom : IsMonHom (modelBaseIso B F).hom := by
  change IsMonHom (𝟙 (ambientBase B.variety F))
  infer_instance

end
end Q484.Curve

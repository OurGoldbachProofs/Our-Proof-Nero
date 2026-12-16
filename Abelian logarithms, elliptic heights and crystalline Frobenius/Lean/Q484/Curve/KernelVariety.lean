import Q484.Curve.SchemeKernel
import Q484.Spread.ConnectedModel

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety) [IsMonHom f]
  (P : AbelianVariety (AlgebraicClosure ℚ))
  (iso : pullback (schemeKernel f).hom (fieldSpecMap ℚ (AlgebraicClosure ℚ)) ≅
    P.variety.left)
  (hover : iso.hom ≫ P.variety.hom = pullback.snd _ _)

def kernelVarietyModel : Q484.Spread.Model (schemeKernel f) P.variety where
  iso := iso.symm
  structural := by
    change iso.inv ≫ pullback.snd _ _ = P.variety.hom
    rw [← hover, Iso.inv_hom_id_assoc]

abbrev kernelVariety : AbelianVariety ℚ :=
  Q484.Spread.Model.abelianVariety (B := P) (kernelVarietyModel W E f P iso hover)

theorem kernelVariety_eq :
    (kernelVariety W E f P iso hover).variety = schemeKernel f := rfl

end
end Q484.Curve

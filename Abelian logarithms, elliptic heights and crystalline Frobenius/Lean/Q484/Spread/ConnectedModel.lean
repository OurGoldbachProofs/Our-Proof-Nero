import Q484.Spread.Connected
import Q484.Spread.Proper

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Spread.Model
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y)

def fibreIso :
    pullback Y.hom (fieldSpecMap K (AlgebraicClosure K)) ≅
      pullback X.hom (fieldSpecMap F (AlgebraicClosure F)) :=
  asIso (pullback.map Y.hom (fieldSpecMap K (AlgebraicClosure K))
    (pullback.snd X.hom (fieldSpecMap F K)) (fieldSpecMap K (AlgebraicClosure K))
    M.iso.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, M.structural]) (by simp)) ≪≫
    geometricFibreIso K X

include M in
theorem connected_iff :
    ConnectedSpace ↥(pullback Y.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme) ↔
      ConnectedSpace ↥(pullback X.hom (fieldSpecMap F (AlgebraicClosure F)) : Scheme) :=
  M.fibreIso.hom.homeomorph.connectedSpace_iff

include M in
theorem connected
    (h : ConnectedSpace ↥(pullback Y.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme)) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap F (AlgebraicClosure F)) : Scheme) :=
  M.connected_iff.mp h

/-- A commutative group model of an abelian variety is itself an abelian variety. -/
abbrev abelianVariety [GrpObj X] [IsCommMonObj X] {B : AbelianVariety K}
    (N : Model X B.variety) : AbelianVariety F where
  variety := X
  group := inferInstance
  comm := inferInstance
  smooth := N.smooth
  proper := N.proper
  connected := N.connected B.connected

end
end Q484.Spread.Model

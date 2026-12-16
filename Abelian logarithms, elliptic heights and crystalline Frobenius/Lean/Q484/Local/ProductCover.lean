import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Local
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

def productOpenMap (U : X.Opens) (V : Y.Opens) :
    pullback (U.ι ≫ f) (V.ι ≫ g) ⟶ pullback f g :=
  pullback.map _ _ _ _ U.ι V.ι (𝟙 Z) (Category.comp_id _) (Category.comp_id _)

instance (U : X.Opens) (V : Y.Opens) : IsOpenImmersion (productOpenMap f g U V) := by
  unfold productOpenMap
  infer_instance

def productOpen (U : X.Opens) (V : Y.Opens) : (pullback f g).Opens :=
  (productOpenMap f g U V).opensRange

def productOpenIso (U : X.Opens) (V : Y.Opens) :
    pullback (U.ι ≫ f) (V.ι ≫ g) ≅ (productOpen f g U V).toScheme :=
  (productOpenMap f g U V).isoOpensRange

theorem productOpen_affine [IsAffine Z] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (productOpen f g U V) := by
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  exact isAffineOpen_opensRange (productOpenMap f g U V)

set_option backward.isDefEq.respectTransparency false in
theorem productOpen_cover {ι κ : Type*} (U : ι → X.Opens) (V : κ → Y.Opens)
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (x : ↥(pullback f g : Scheme.{u})) :
    ∃ i j, x ∈ productOpen f g (U i) (V j) := by
  let W := Scheme.Pullback.openCoverOfLeftRight
    (X.openCoverOfIsOpenCover U hU) (Y.openCoverOfIsOpenCover V hV) f g
  exact ⟨(W.idx x).1, (W.idx x).2, W.covers x⟩

end
end Q484.Local

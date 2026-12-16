import Q484.Spread.GroupExtensionPoints
import Q484.Spread.Connected

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]

abbrev baseChangeAbelian [Algebra.IsAlgebraic F K] (A : AbelianVariety F) :
    AbelianVariety K where
  variety := baseChange K A.variety
  group := Functor.grpObjObj
  comm := baseChangeComm K A.variety
  smooth := MorphismProperty.pullback_snd _ _ A.smooth
  proper := MorphismProperty.pullback_snd _ _ A.proper
  connected := baseChangeConnected K A

variable {A : AbelianVariety F} (E : VectorExtension A)

def baseChangeKernel (U : Over (Spec (.of K))) :
    (Fin E.degree → Γ(U.left, ⊤)) →+ schemePoints (baseChange K E.total) U :=
  (baseChangePoints (fieldSpecMap F K) E.total U).toAddMonoidHom.comp
    (E.kernel ((Over.map (fieldSpecMap F K)).obj U))

def baseChangeExtension [Algebra.IsAlgebraic F K] :
    VectorExtension (baseChangeAbelian K A) where
  total := baseChange K E.total
  group := Functor.grpObjObj
  comm := baseChangeComm K E.total
  finiteType := MorphismProperty.pullback_snd _ _ E.finiteType
  quasiCompact := MorphismProperty.pullback_snd _ _ E.quasiCompact
  separated := MorphismProperty.pullback_snd _ _ E.separated
  projection := (Over.pullback (fieldSpecMap F K)).map E.projection
  smooth := MorphismProperty.of_isPullback
    (baseChangeSquare (fieldSpecMap F K) E.projection).flip E.smooth
  onto := MorphismProperty.of_isPullback
    (baseChangeSquare (fieldSpecMap F K) E.projection).flip E.onto
  degree := E.degree
  kernel := baseChangeKernel K E
  natural := by
    intro T U a v
    exact (baseChangePoints_natural (fieldSpecMap F K) E.total a
      (E.kernel ((Over.map (fieldSpecMap F K)).obj T) v)).trans
        (congrArg (baseChangePoints (fieldSpecMap F K) E.total U)
          (E.natural ((Over.map (fieldSpecMap F K)).map a) v))
  faithful U := (baseChangePoints (fieldSpecMap F K) E.total U).injective.comp
    (E.faithful ((Over.map (fieldSpecMap F K)).obj U))
  additive := by
    intro U x y
    let f := fieldSpecMap F K
    let p := (Over.pullback f).map E.projection
    suffices h : Additive.ofMul ((x + y).toMul ≫ p) =
        Additive.ofMul (x.toMul ≫ p) + Additive.ofMul (y.toMul ≫ p) from
      congrArg Additive.toMul h
    apply (baseChangePoints f A.variety U).symm.injective
    let e := (baseChangePoints f E.total U).symm
    let d := (baseChangePoints f A.variety U).symm
    refine (baseChangePoints_project f E.projection U (x + y)).trans ?_
    refine Eq.trans ?_ (map_add d _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (baseChangePoints_project f E.projection U x)
      (baseChangePoints_project f E.projection U y)).symm
    exact (congrArg (E.project _) (map_add e x y)).trans (map_add (E.project _) (e x) (e y))
  exactness := by
    intro U x
    let f := fieldSpecMap F K
    let e := baseChangePoints f E.total U
    let d := (baseChangePoints f A.variety U).symm
    refine Iff.trans (d.injective.eq_iff).symm ?_
    refine Iff.trans (Iff.of_eq (congrArg₂ Eq (baseChangePoints_project f E.projection U x)
      (map_zero d))) ?_
    refine Iff.trans (E.exactness _ (e.symm x)) ?_
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (congrArg e hv).trans (e.apply_symm_apply x)⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, (e.symm_apply_apply _).symm.trans (congrArg e.symm hv)⟩

end
end Q484.Spread

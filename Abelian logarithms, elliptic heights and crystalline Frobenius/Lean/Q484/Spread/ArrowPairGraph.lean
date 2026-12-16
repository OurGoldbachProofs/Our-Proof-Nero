import Q484.Spread.KernelSquare
import Q484.Spread.ConnectedModelKernel
import Q484.Spread.MorphismBaseChange
import Q484.Spread.GroupExtension
import Q484.Spread.Fpqc

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {A : AbelianVariety F} {B : AbelianVariety K}
    {X : Over (Spec (.of F))} (V : VectorExtension B)
    (M : Model X V.total) (N : Model A.variety B.variety)

def pairVertex (n : ℕ) (A : AbelianVariety F) (X : Over (Spec (.of F))) :
    Option Bool → Over (Spec (.of F))
  | none => X
  | some true => A.variety
  | some false => kernelTest F n

def pairVertexModel : ∀ j, Model (pairVertex V.degree A X j)
    (pairVertex V.degree B V.total j)
  | none => M
  | some true => N
  | some false => kernelTestModel F K V.degree

def pairSource : Bool → Option Bool
  | true => none
  | false => some false

def pairTarget : Bool → Option Bool
  | true => some true
  | false => none

def pairEdge : ∀ j, pairVertex V.degree B V.total (pairSource j) ⟶
    pairVertex V.degree B V.total (pairTarget j)
  | true => V.projection
  | false => kernelArrow V

theorem pairKernelFinite (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (kernelTest F n).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)))
  apply HasRingHomProperty.Spec_iff.mpr
  change (algebraMap F (MvPolynomial (Fin n) F)).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem descendPairGraph [Algebra.IsAlgebraic F K] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (L : ∀ j, Model (baseChange E (pairVertex V.degree A X j))
          (pairVertex V.degree B V.total j))
        (b : ∀ j, baseChange E (pairVertex V.degree A X (pairSource j)) ⟶
          baseChange E (pairVertex V.degree A X (pairTarget j))),
        (∀ j, (L j).proj ≫ pullback.fst (pairVertex V.degree A X j).hom
          (fieldSpecMap F E) = (pairVertexModel V M N j).proj) ∧
        ∀ j, (pairEdge V j).left ≫ (L (pairTarget j)).proj =
          (L (pairSource j)).proj ≫ (b j).left := by
  have ht (j : Option Bool) : LocallyOfFiniteType (pairVertex V.degree A X j).hom := by
    rcases j with _ | (_ | _)
    · exact M.descend @LocallyOfFiniteType V.finiteType
    · exact pairKernelFinite F V.degree
    · exact inferInstanceAs (LocallyOfFiniteType A.variety.hom)
  have hc (j : Option Bool) : CompactSpace (pairVertex V.degree A X j).left := by
    rcases j with _ | (_ | _)
    · have : CompactSpace V.total.left := QuasiCompact.compactSpace_of_compactSpace V.total.hom
      exact Function.Surjective.compactSpace M.proj.continuous M.surj
    · exact inferInstanceAs (CompactSpace (Spec (.of (MvPolynomial (Fin V.degree) F))))
    · exact QuasiCompact.compactSpace_of_compactSpace A.variety.hom
  have hq (j : Option Bool) : QuasiSeparatedSpace (pairVertex V.degree A X j).left := by
    have : IsLocallyNoetherian (pairVertex V.degree A X j).left :=
      LocallyOfFiniteType.isLocallyNoetherian (pairVertex V.degree A X j).hom
    infer_instance
  exact Tower.descendBaseChangeGraph F K pairSource pairTarget
    (pairVertex V.degree A X) (pairVertex V.degree B V.total) (pairVertexModel V M N)
    (pairEdge V)

end
end Q484.Spread

import Q484.Spread.AffineGraph
import Q484.Spread.ConnectedModel
import Q484.Spread.LawFactor
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] {B : AbelianVariety K} (V : VectorExtension B)

private theorem secondGroupModel {F : Type} [Field F] [NumberField F]
    [Algebra F K] [Algebra.IsAlgebraic F K]
    {X Y : Over (Spec (.of F))} [GrpObj X] [IsCommMonObj X]
    (N : Model X B.variety) (hn : IsMonHom N.overIso.hom) (M : Model Y V.total) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra L K)
      (A : AbelianVariety L) (Z : Over (Spec (.of L))) (_ : GrpObj Z) (_ : IsCommMonObj Z)
      (P : Model A.variety B.variety) (Q : Model Z V.total),
      IsMonHom P.overIso.hom ∧ IsMonHom Q.overIso.hom ∧ P.respectsAdd ∧ Q.respectsAdd := by
  have : CompactSpace V.total.left := QuasiCompact.compactSpace_of_compactSpace V.total.hom
  have : CompactSpace Y.left := M.compactSource
  have : QuasiSeparatedSpace Y.left := M.quasiSeparatedSource
  have : LocallyOfFiniteType Y.hom := M.locallyOfFiniteType
  obtain ⟨E, hE, Q, _, g, c, ha, hq⟩ := M.descendGroupHom
  obtain ⟨P, _, hb, hp⟩ := N.factorGroupHom hn E
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
  exact ⟨E, inferInstance, NumberField.of_module_finite F E, inferInstance,
    Model.abelianVariety (B := B) P, baseChange E Y, g, c, P, Q, hp, hq, hb, ha⟩

theorem pairedGroupModels [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
      (A : AbelianVariety F) (X : Over (Spec (.of F))) (_ : GrpObj X) (_ : IsCommMonObj X)
      (N : Model A.variety B.variety) (M : Model X V.total),
      IsMonHom N.overIso.hom ∧ IsMonHom M.overIso.hom ∧ N.respectsAdd ∧ M.respectsAdd := by
  let Z : Bool → Over (Spec (.of K)) := fun i => if i then B.variety else V.total
  have : ∀ i, CompactSpace (Z i).left := by
    intro i
    cases i
    · exact QuasiCompact.compactSpace_of_compactSpace V.total.hom
    · exact QuasiCompact.compactSpace_of_compactSpace B.variety.hom
  have : ∀ i, LocallyOfFiniteType (Z i).hom := by
    intro i
    cases i
    · exact inferInstanceAs (LocallyOfFiniteType V.total.hom)
    · exact inferInstanceAs (LocallyOfFiniteType B.variety.hom)
  have : ∀ i, IsSeparated (Z i).hom := by
    intro i
    cases i
    · exact inferInstanceAs (IsSeparated V.total.hom)
    · exact inferInstanceAs (IsSeparated B.variety.hom)
  obtain ⟨F, hF, _, X, hc, hq, ht, ⟨M⟩⟩ :=
    finiteSchemeModels Z (⊥ : IntermediateField ℚ K)
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : NumberField F := NumberField.of_module_finite ℚ F
  let P : Model (X true) B.variety := M true
  let Q : Model (X false) V.total := M false
  obtain ⟨E, hE, N, _, g, c, _, hn⟩ := P.descendGroupHom
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨L, _⟩ := Q.factor E (baseChangeModel E (X false))
  exact secondGroupModel V N hn L

end Q484.Spread

import Q484.Spread.LawMapModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.Functor
open scoped CategoryTheory.MonObj

namespace Q484.Spread.Model
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
    (M : Model X Y)

def lawVertex {S : Scheme.{0}} (Z : Over S) : Option Bool → Over S
  | none => Z
  | some true => Z ⊗ Z
  | some false => 𝟙_ _

def lawVertexModel : ∀ j, Model (lawVertex X j) (lawVertex Y j)
  | none => M
  | some true => M.squareModel
  | some false => unitModel F K

def lawEdge (Y : Over (Spec (.of K))) [GrpObj Y] : ∀ j, lawVertex Y j ⟶ lawVertex Y none
  | none => ι[Y]
  | some true => μ[Y]
  | some false => η[Y]

theorem graphOfLaws [Algebra.IsAlgebraic F K] [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] [LocallyOfFiniteType X.hom] [GrpObj Y] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (L : ∀ j, Model (baseChange E (lawVertex X j)) (lawVertex Y j))
        (b : ∀ j, baseChange E (lawVertex X j) ⟶ baseChange E (lawVertex X none)),
        (∀ j, (L j).proj ≫ pullback.fst (lawVertex X j).hom (fieldSpecMap F E) =
          (M.lawVertexModel j).proj) ∧
        ∀ j, (lawEdge Y j).left ≫ (L none).proj = (L j).proj ≫ (b j).left := by
  have hc (j : Option Bool) : CompactSpace (lawVertex X j).left := by
    rcases j with _ | (_ | _)
    · exact inferInstanceAs (CompactSpace X.left)
    · exact inferInstanceAs (CompactSpace (Spec (.of F)))
    · exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst X.hom X.hom)
  have hq (j : Option Bool) : QuasiSeparatedSpace (lawVertex X j).left := by
    rcases j with _ | (_ | _)
    · exact inferInstanceAs (QuasiSeparatedSpace X.left)
    · exact inferInstanceAs (QuasiSeparatedSpace (Spec (.of F)))
    · exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst X.hom X.hom)
  have ht (j : Option Bool) : LocallyOfFiniteType (lawVertex X j).hom := by
    rcases j with _ | (_ | _)
    · exact inferInstanceAs (LocallyOfFiniteType X.hom)
    · exact inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of F))))
    · exact inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom))
  exact Tower.descendBaseChangeGraph F K id (fun _ => none)
    (lawVertex X) (lawVertex Y) M.lawVertexModel (lawEdge Y)

theorem compareSquare (E : IntermediateField F K)
    (L : Model (baseChange E X) Y)
    (hL : L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj)
    (P : Model (baseChange E (X ⊗ X)) (Y ⊗ Y))
    (hP : P.proj ≫ pullback.fst (X ⊗ X).hom (fieldSpecMap F E) = M.squareModel.proj) :
    L.squareModel.proj ≫ (LaxMonoidal.μ (Over.pullback (fieldSpecMap F E)) X X).left =
      P.proj := by
  apply pullback.hom_ext
  · rw [hP]
    apply Over.tensorObj_ext
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst,
        ← Category.assoc, squareModel_fst, Category.assoc, hL, squareModel_fst]
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd,
        ← Category.assoc, squareModel_snd, Category.assoc, hL, squareModel_snd]
  · exact (Category.assoc _ _ _).trans
      ((congrArg (L.squareModel.proj ≫ ·)
        (Over.w (LaxMonoidal.μ (Over.pullback (fieldSpecMap F E)) X X))).trans
          (L.squareModel.comm.trans P.comm.symm))

theorem compareUnit (E : IntermediateField F K)
    (P : Model (baseChange E (𝟙_ (Over (Spec (.of F))))) (𝟙_ (Over (Spec (.of K))))) :
    (unitModel E K).proj ≫ (LaxMonoidal.ε (Over.pullback (fieldSpecMap F E))).left =
      P.proj := by
  apply (cancel_mono (pullback.snd (𝟙 (Spec (.of F))) (fieldSpecMap F E))).mp
  exact (Category.assoc _ _ _).trans
    ((congrArg ((unitModel E K).proj ≫ ·)
      (Over.w (LaxMonoidal.ε (Over.pullback (fieldSpecMap F E))))).trans
        ((unitModel E K).comm.trans P.comm.symm))

end
end Q484.Spread.Model

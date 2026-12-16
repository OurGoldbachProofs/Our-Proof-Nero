import Q484.Spread.LawMapGraph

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

/-- The multiplication, inverse and unit of a group scheme over an algebraic
extension descend simultaneously to the same finite extension of the model's
ground field. Each map is compared through the same base change isomorphism. -/
theorem descendLawMaps [Algebra.IsAlgebraic F K] [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] [LocallyOfFiniteType X.hom] [GrpObj Y] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ L : Model (baseChange E X) Y,
        L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj ∧
        ∃ (m : baseChange E X ⊗ baseChange E X ⟶ baseChange E X)
          (i : baseChange E X ⟶ baseChange E X)
          (e : 𝟙_ (Over (Spec (.of E))) ⟶ baseChange E X),
          (L.overIso.hom ⊗ₘ L.overIso.hom) ≫
            LaxMonoidal.μ (Over.pullback (fieldSpecMap E K)) (baseChange E X) (baseChange E X) ≫
              (Over.pullback (fieldSpecMap E K)).map m = μ[Y] ≫ L.overIso.hom ∧
          L.overIso.hom ≫ (Over.pullback (fieldSpecMap E K)).map i = ι[Y] ≫ L.overIso.hom ∧
          LaxMonoidal.ε (Over.pullback (fieldSpecMap E K)) ≫
            (Over.pullback (fieldSpecMap E K)).map e = η[Y] ≫ L.overIso.hom := by
  obtain ⟨E, hE, N, b, hN, hb⟩ := M.graphOfLaws
  let L : Model (baseChange E X) Y := N none
  let m : baseChange E X ⊗ baseChange E X ⟶ baseChange E X :=
    LaxMonoidal.μ (Over.pullback (fieldSpecMap F E)) X X ≫ b (some true)
  let e : 𝟙_ (Over (Spec (.of E))) ⟶ baseChange E X :=
    LaxMonoidal.ε (Over.pullback (fieldSpecMap F E)) ≫ b (some false)
  refine ⟨E, hE, L, hN none, m, b none, e, ?_, ?_, ?_⟩
  · have hm : μ[Y].left ≫ L.proj = L.squareModel.proj ≫ m.left := by
      dsimp only [m, Over.comp_left]
      exact (hb (some true)).trans
        ((congrArg (fun f => f ≫ (b (some true)).left)
          (M.compareSquare E L (hN none) (N (some true)) (hN (some true))).symm).trans
          (Category.assoc _ _ _))
    rw [← Category.assoc]
    exact L.overIso_map L.squareModel μ[Y] m hm
  · exact L.overIso_map L ι[Y] (b none) (hb none)
  · have he : η[Y].left ≫ L.proj = (unitModel E K).proj ≫ e.left := by
      dsimp only [e, Over.comp_left]
      exact (hb (some false)).trans
        ((congrArg (fun f => f ≫ (b (some false)).left)
          (compareUnit E (N (some false))).symm).trans (Category.assoc _ _ _))
    exact L.overIso_map (unitModel E K) η[Y] e he

end
end Q484.Spread.Model

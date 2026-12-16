import Q484.Spread.Fpqc

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Spread.Model

private theorem descendDiagonal {C : Type*} [Category C] [HasPullbacks C]
    (P Q : MorphismProperty C) [P.DescendsAlong Q] [P.RespectsIso]
    [Q.IsStableUnderBaseChange] : P.diagonal.DescendsAlong Q := inferInstance

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  (M : Model X Y)

include M

theorem universallyClosed [UniversallyClosed Y.hom] : UniversallyClosed X.hom :=
  M.descend @UniversallyClosed inferInstance

theorem locallyOfFiniteType [LocallyOfFiniteType Y.hom] : LocallyOfFiniteType X.hom :=
  M.descend @LocallyOfFiniteType inferInstance

/-- The diagonal is a preimmersion, so it suffices to descend universal closedness. -/
theorem separated [IsSeparated Y.hom] : IsSeparated X.hom := by
  have stable : MorphismProperty.IsStableUnderBaseChange
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) := by
    constructor
    intro _ _ _ _ _ _ _ _ sq h
    obtain ⟨⟨hs, hf⟩, hq⟩ := h
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) sq hs,
      MorphismProperty.of_isPullback (P := @Flat) sq hf⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) sq hq⟩
  have hIso : MorphismProperty.RespectsIso (@UniversallyClosed : MorphismProperty Scheme.{0}) :=
    universallyClosed_respectsIso
  have hd := descendDiagonal (@UniversallyClosed : MorphismProperty Scheme.{0})
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact)
  have : UniversallyClosed (pullback.diagonal X.hom) :=
    M.descend (MorphismProperty.diagonal @UniversallyClosed)
      (inferInstance : UniversallyClosed (pullback.diagonal Y.hom))
  exact ⟨IsClosedImmersion.of_isPreimmersion _
    (pullback.diagonal X.hom).isClosedMap.isClosed_range⟩

theorem proper [IsProper Y.hom] : IsProper X.hom :=
  (isProper_iff _).mpr ⟨M.separated, M.universallyClosed, M.locallyOfFiniteType⟩

end Q484.Spread.Model

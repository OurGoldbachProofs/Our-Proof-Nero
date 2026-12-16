import Q484.Spread.LawComplete

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread.Model

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  (M : Model X Y)

theorem respectsAdd_of_isMonHom [GrpObj X] [IsCommMonObj X] [GrpObj Y]
    (h : IsMonHom M.overIso.hom) : M.respectsAdd :=
  M.respectsAdd_of_mul M.overIso rfl (IsMonHom.mul_hom M.overIso.hom).symm

/-- The comparison of group schemes is multiplicative on all test schemes. -/
theorem descendGroupHom [Algebra.IsAlgebraic F K] [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] [LocallyOfFiniteType X.hom] [GrpObj Y] [IsCommMonObj Y] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ L : Model (baseChange E X) Y,
        L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj ∧
        ∃ _ : GrpObj (baseChange E X), ∃ _ : IsCommMonObj (baseChange E X),
          L.respectsAdd ∧ IsMonHom L.overIso.hom := by
  obtain ⟨E, hE, L, hL, m, i, e, hm, hi, he⟩ := M.descendLawMaps
  obtain ⟨g, c, hmul, _, hone⟩ := descendGroupLaw (Over.pullback (fieldSpecMap E K)) L.overIso
    (field_pullback_injective (K := K)) m i e hm hi he
  rw [← hmul] at hm
  rw [← hone] at he
  have h : IsMonHom L.overIso.hom := ⟨he.symm, hm.symm⟩
  exact ⟨E, hE, L, hL, g, c, L.respectsAdd_of_isMonHom h, h⟩

end Q484.Spread.Model

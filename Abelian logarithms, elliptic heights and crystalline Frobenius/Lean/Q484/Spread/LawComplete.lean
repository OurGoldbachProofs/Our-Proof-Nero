import Q484.Spread.LawMap
import Q484.Spread.LawModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Spread.Model

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  (M : Model X Y)

/-- A commutative group law descends to one finite intermediate field.
The comparison preserves the original projection and the addition of points. -/
theorem descendGroup [Algebra.IsAlgebraic F K] [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] [LocallyOfFiniteType X.hom] [GrpObj Y] [IsCommMonObj Y] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ L : Model (baseChange E X) Y,
        L.proj ≫ pullback.fst X.hom (fieldSpecMap F E) = M.proj ∧
        ∃ _ : GrpObj (baseChange E X), ∃ _ : IsCommMonObj (baseChange E X), L.respectsAdd := by
  obtain ⟨E, hE, L, hL, m, i, e, hm, hi, he⟩ := M.descendLawMaps
  exact ⟨E, hE, L, hL, L.group_of_laws L.overIso rfl m i e hm hi he⟩

end Q484.Spread.Model

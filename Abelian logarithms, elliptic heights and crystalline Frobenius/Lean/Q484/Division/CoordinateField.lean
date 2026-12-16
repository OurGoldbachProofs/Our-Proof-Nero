import Q484.Division.Minimal
import Q484.Division.Coordinates

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E]

/-- All values of regular functions defined on affine neighbourhoods of
the geometric points of the fiber [N]⁻¹P. -/
def fiberCoordinates (N : ℕ) (P : fieldRows E Ω) : Set Ω :=
  {z | ∃ y : fieldRows E Ω, N • y = P ∧ z ∈ pointCoordinates y}

theorem adjoin_fiber_isLeast (N : ℕ) (P : fieldRows E Ω) :
    IsLeast {L : IntermediateField K Ω | ∀ y : fieldRows E Ω, N • y = P →
      ∃ x, towerPoints K L Ω E x = y}
      (IntermediateField.adjoin K (fiberCoordinates E N P)) := by
  constructor
  · intro y hy
    apply (descends_iff_coordinates _ y).mpr
    intro z hz
    exact IntermediateField.subset_adjoin K _ (show z ∈ fiberCoordinates E N P from ⟨y, hy, hz⟩)
  · intro L hL
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨y, hy, hz⟩
    exact (descends_iff_coordinates L y).mp (hL y hy) hz

/-- This is the coordinate field in Milne, Corollary 20.8. -/
theorem markedField_eq_adjoin [IsGalois K Ω] (N : ℕ) (Q : fieldRows E Ω) :
    IntermediateField.fixedField (markedStabilizer K Ω N Q) =
      IntermediateField.adjoin K (fiberCoordinates E N (N • Q)) :=
  (markedField_isLeast E N Q).unique (adjoin_fiber_isLeast E N (N • Q))

end Q484.Division

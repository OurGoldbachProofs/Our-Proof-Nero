import Q484.Curve.FieldEndDivision
import Q484.Curve.FieldEndFinite
import Q484.Curve.DivisionShrink

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped TensorProduct CategoryTheory.MonObj
set_option maxHeartbeats 1500000

theorem simpleFieldAlgebra {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosed F] (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    [Nontrivial A.points] (ff : A.MilneFiniteFlat) (simple : modelSimple A B iso)
    (fg : Module.Finite ℤ ↥(fieldEndRing A F)) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D) (_ : CharZero D)
      (_ : FiniteDimensional ℚ D), Nonempty ((ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) := by
  letI := fieldEndFinite A B iso fg
  letI := fieldEndDivision A B iso ff simple
  obtain ⟨D,hd,ha,⟨R⟩⟩ := divisionShrink (ℚ ⊗[ℤ] fieldEndRing B F)
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap ℚ D).injective
  exact ⟨D,hd,ha,inferInstance,Module.Finite.of_surjective R.toLinearMap R.surjective,⟨R⟩⟩

end Q484.Curve

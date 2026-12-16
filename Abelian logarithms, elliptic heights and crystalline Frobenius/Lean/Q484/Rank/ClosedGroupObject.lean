import Mathlib

namespace Q484.Rank
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 900000 in
/-- A subobject closed under the ambient group operations inherits the
commutative group structure, and its inclusion is a homomorphism. -/
theorem closedGroupObject {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X A : C} [GrpObj A] [IsCommMonObj A] (i : X ⟶ A) [Mono i]
    (one : 𝟙_ C ⟶ X) (mul : X ⊗ X ⟶ X) (inv : X ⟶ X)
    (hone : one ≫ i = 1) (hmul : mul ≫ i = (fst X X ≫ i) * (snd X X ≫ i))
    (hinv : inv ≫ i = i⁻¹) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  let g : GrpObj X :=
    { one := one
      mul := mul
      inv := inv
      one_mul := by
        apply (cancel_mono i).mp
        simp [hone, hmul, MonObj.comp_mul, leftUnitor_hom]
      mul_one := by
        apply (cancel_mono i).mp
        simp [hone, hmul, MonObj.comp_mul, rightUnitor_hom]
      mul_assoc := by
        apply (cancel_mono i).mp
        simp [hmul, MonObj.comp_mul, _root_.mul_assoc]
      left_inv := by
        apply (cancel_mono i).mp
        simp [hone, hmul, hinv, MonObj.comp_mul]
      right_inv := by
        apply (cancel_mono i).mp
        simp [hone, hmul, hinv, MonObj.comp_mul] }
  refine ⟨g, ?_, ?_⟩
  · constructor
    apply (cancel_mono i).mp
    change (_ ≫ mul) ≫ i = mul ≫ i
    simp [hmul, MonObj.comp_mul, _root_.mul_comm]
  · constructor
    · change one ≫ i = _
      rw [MonObj.one_eq_one]
      exact hone
    · change mul ≫ i = _
      rw [MonObj.mul_eq_mul, MonObj.comp_mul]
      simp [hmul]

end Q484.Rank

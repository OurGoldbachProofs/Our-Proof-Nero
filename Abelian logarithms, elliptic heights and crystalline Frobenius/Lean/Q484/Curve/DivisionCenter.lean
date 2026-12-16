import Mathlib

namespace Q484.Curve
noncomputable section

universe u v
variable (D : Type u) [DivisionRing D] [Algebra ℚ D]

abbrev divisionCenter := ↥(Subalgebra.center ℚ D)

abbrev divisionCenterField : Field (divisionCenter D) :=
  (IsSimpleRing.isField_center D).toField

section
local instance : Field (divisionCenter D) := divisionCenterField D

abbrev divisionCenterAlgebra : Algebra (divisionCenter D) D where
  algebraMap := (Subalgebra.center ℚ D).val.toRingHom
  smul a x := (a : D) * x
  commutes' a x := (Subring.mem_center_iff.mp (show (a : D) ∈ Subring.center D from a.property) x).symm
  smul_def' _ _ := rfl

attribute [local instance] divisionCenterAlgebra
local instance : Module (divisionCenter D) D := (divisionCenterAlgebra D).toModule

theorem divisionCenter_tower : IsScalarTower ℚ (divisionCenter D) D :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem divisionCenter_central : Algebra.IsCentral (divisionCenter D) D := by
  constructor
  intro x hx
  exact ⟨⟨x,hx⟩,rfl⟩

variable [FiniteDimensional ℚ D]

theorem divisionCenter_finite : FiniteDimensional ℚ (divisionCenter D) :=
  Module.Finite.of_injective (Subalgebra.center ℚ D).val.toLinearMap Subtype.val_injective

theorem divisionCenter_finite_over (K : Type u) [Field K] [Algebra ℚ K]
    [Algebra K D] [IsScalarTower ℚ K D] : FiniteDimensional K D :=
  Module.Finite.of_restrictScalars_finite ℚ K D

def withDivisionCenter {P : Sort v}
    (build : ∀ (K : Type u) [Field K] [CharZero K] [Algebra ℚ K] [Algebra K D]
      [Algebra.IsCentral K D] [FiniteDimensional ℚ K] [FiniteDimensional K D]
      [IsScalarTower ℚ K D], P) : P := by
  have applyCenter (K : Type u) [Field K] [Algebra ℚ K] [Algebra K D]
      [Algebra.IsCentral K D] [FiniteDimensional ℚ K] [IsScalarTower ℚ K D] : P := by
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    letI := divisionCenter_finite_over D K
    exact build K
  exact @applyCenter (divisionCenter D) (divisionCenterField D)
    (inferInstanceAs (Algebra ℚ (divisionCenter D))) (divisionCenterAlgebra D)
    (divisionCenter_central D) (divisionCenter_finite D) (divisionCenter_tower D)

end
end
end Q484.Curve

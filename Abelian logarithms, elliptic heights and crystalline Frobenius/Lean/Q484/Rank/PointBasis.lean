import Q484.Rank.Tensor

namespace Q484.Rank

open Module

/-- Choose a left basis in the image of the rational points by clearing
each denominator independently. No commutativity of D is required. -/
theorem exists_point_basis (G : Type*) [AddCommGroup G]
    (D : Type*) [DivisionRing D] [Algebra ℚ D] [CharZero D]
    [Module D (TensorProduct ℤ ℚ G)]
    [IsScalarTower ℚ D (TensorProduct ℤ ℚ G)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ G)] :
    ∃ v : Fin (finrank D (TensorProduct ℤ ℚ G)) → G,
      ∃ b : Basis (Fin (finrank D (TensorProduct ℤ ℚ G))) D (TensorProduct ℤ ℚ G),
        ∀ i, rationalTensor G (v i) = b i := by
  classical
  letI : Module.Finite D (TensorProduct ℤ ℚ G) :=
    Module.Finite.of_restrictScalars_finite ℚ D (TensorProduct ℤ ℚ G)
  let b := Module.finBasis D (TensorProduct ℤ ℚ G)
  choose a ha h using fun i => rationalTensor_denominator (b i)
  choose v hv using h
  have hu : ∀ i, IsUnit (a i : D) := fun i =>
    isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (ha i))
  refine ⟨v, b.isUnitSMul (w := fun i => (a i : D)) hu, fun i => ?_⟩
  rw [Basis.isUnitSMul_apply, Int.cast_smul_eq_zsmul]
  exact (hv i).symm

end Q484.Rank

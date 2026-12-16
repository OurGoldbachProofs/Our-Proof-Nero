import Q484.Curve.FieldSigmaRank
import Q484.Curve.DenseEndRows

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower schemePointZariski pointZariski
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaDirectRank {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {m : ℕ} (A : AbelianVariety F) (S : Subalgebra ℚ (ℚ ⊗[ℤ] fieldEndRing A F))
    (v : Fin m → A.points) (P : AbelianVariety F) (π : Fin m → (P.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : Fin m => A.variety) P.variety π))
    (z : P.points) (hz : ∀ i, z.toMul ≫ π i = (v i).toMul) (hd : P.cyclicDense z)
    (U : Submodule ℚ (ℚ ⊗[ℤ] A.points))
    (hu : U = LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m)
      (fieldSigmaRow A S v))) :
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S v i) ∧
    ∀ y ∈ U, ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S v i), ∑ i, (x i).val = y := by
  rw [hu]
  exact fieldSigmaRank A S v (dense_rational_end_rows A P π h v z hz hd)

end Q484.Curve




import Q484.Spread.AffineOverlap
import Q484.Spread.MorphismFamily

open CategoryTheory AlgebraicGeometry

namespace Q484.Spread

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [IsSeparated f] [LocallyOfFiniteType f]

theorem existsCoverModel (U : X.OpenCover) [Finite U.I₀] [∀ i, IsAffine (U.X i)]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      Nonempty (CoverModel f U E) := by
  obtain ⟨F, hF, hD, Y, ha, ht, ⟨M⟩⟩ := affineCoverDescent f U D
  let : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨E, hE, Z, hZ, htZ, N, b, hb⟩ := Tower.descendModelFamily F K
    (overlapSource U) (overlapTarget U) Y (coverDiagram f U) M (overlapArrow f U)
  have hsub : F ≤ E.restrictScalars ℚ := fun x hx =>
    E.algebraMap_mem (⟨x, hx⟩ : F)
  exact ⟨E.restrictScalars ℚ, FiniteDimensional.trans ℚ F E, hD.trans hsub,
    ⟨⟨Z, hZ, htZ, N, b, hb⟩⟩⟩

theorem existsFiniteCoverModel [CompactSpace X]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      Nonempty (CoverModel f X.affineCover.finiteSubcover E) := by
  let V := X.affineCover.finiteSubcover
  let : ∀ i, IsAffine (V.X i) := fun i =>
    Scheme.isAffine_affineCover X (X.affineCover.idx i.1)
  exact existsCoverModel f V D

end Q484.Spread

import Q484.Spread.AffineGraph
import Q484.Spread.ConnectedModel
import Q484.Spread.LawComplete

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- A geometric abelian variety has a number-field model. The two finite
extensions account for the underlying scheme and the group operations. -/
theorem abelian_model (B : AbelianVariety K)
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ D ≤ F ∧
      ∃ E : IntermediateField F K, FiniteDimensional F E ∧ NumberField E ∧
        ∃ (A : AbelianVariety E) (M : Model A.variety B.variety), M.respectsAdd := by
  have : CompactSpace B.variety.left := QuasiCompact.compactSpace_of_compactSpace B.variety.hom
  obtain ⟨F, hF, hD, X, ⟨P⟩⟩ := individualModel B.variety D
  have : CompactSpace X.left := P.compactSource
  have : QuasiSeparatedSpace X.left := P.quasiSeparatedSource
  have : LocallyOfFiniteType X.hom := P.locallyOfFiniteType
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : NumberField F := NumberField.of_module_finite ℚ F
  obtain ⟨E, hE, M, _, g, hc, ha⟩ := P.descendGroup
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
  exact ⟨F, hF, hD, E, hE, NumberField.of_module_finite F E,
    Model.abelianVariety (B := B) M, M, ha⟩

theorem exists_abelian_model (B : AbelianVariety K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
      (A : AbelianVariety F) (M : Model A.variety B.variety), M.respectsAdd := by
  obtain ⟨F, hF, _, E, hE, hn, A, M, hm⟩ := abelian_model B ⊥
  exact ⟨E, inferInstance, hn, inferInstance, A, M, hm⟩

end Q484.Spread

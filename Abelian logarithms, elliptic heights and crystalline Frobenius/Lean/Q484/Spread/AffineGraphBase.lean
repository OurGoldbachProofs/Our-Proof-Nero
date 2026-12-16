import Q484.Spread.AffineProperties
import Q484.Spread.MorphismFamily

open CategoryTheory AlgebraicGeometry

namespace Q484.Spread

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable {ι τ : Type*} [Finite ι] [Finite τ]
    (Y : ι → Over (Spec (.of K))) [∀ i, CompactSpace (Y i).left]
    [∀ i, LocallyOfFiniteType (Y i).hom]

theorem commonFiniteGraph
    (H : ∀ i, ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ X : Over (Spec (.of F)), Nonempty (Model X (Y i)))
    (s t : τ → ι) (a : ∀ j, Y (s j) ⟶ Y (t j))
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), (∀ i, CompactSpace (X i).left) ∧
        (∀ i, QuasiSeparatedSpace (X i).left) ∧ (∀ i, LocallyOfFiniteType (X i).hom) ∧
        ∃ (M : ∀ i, Model (X i) (Y i)) (b : ∀ j, X (s j) ⟶ X (t j)),
          ∀ j, (a j).left ≫ (M (t j)).proj = (M (s j)).proj ≫ (b j).left := by
  obtain ⟨F, hF, hD, X, hc, hq, ht, ⟨M⟩⟩ := commonFiniteModels Y H D
  let : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨E, hE, N, b, _, hb⟩ := Tower.descendModelGraph F K s t X Y M a
  have hsub : F ≤ E.restrictScalars ℚ := fun x hx => E.algebraMap_mem (⟨x, hx⟩ : F)
  exact ⟨E.restrictScalars ℚ, FiniteDimensional.trans ℚ F E, hD.trans hsub,
    fun i => Tower.extendObject F K E (X i), fun i => (N i).compactSource,
    fun i => (N i).quasiSeparatedSource, fun i => (N i).locallyOfFiniteType, N, b, hb⟩

end Q484.Spread

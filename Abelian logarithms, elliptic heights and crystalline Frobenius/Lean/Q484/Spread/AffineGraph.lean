import Q484.Spread.AffineProperties
import Q484.Spread.AffineGraphBase
import Q484.Spread.AffineCommon
import Q484.Spread.GlueModel

open CategoryTheory AlgebraicGeometry

namespace Q484.Spread

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem individualModel (Y : Over (Spec (.of K))) [CompactSpace Y.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : Over (Spec (.of E)), Nonempty (Model X Y) := by
  obtain ⟨E, hE, hD, ⟨C⟩⟩ := existsFiniteCoverModel Y.hom D
  exact ⟨E, hE, hD, Over.mk C.structuralMap, ⟨C.gluedModel⟩⟩

variable {ι τ : Type*} [Finite ι] [Finite τ]
    (Y : ι → Over (Spec (.of K))) [∀ i, CompactSpace (Y i).left]
    [∀ i, LocallyOfFiniteType (Y i).hom] [∀ i, IsSeparated (Y i).hom]

theorem finiteSchemeModels (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), (∀ i, CompactSpace (X i).left) ∧
        (∀ i, QuasiSeparatedSpace (X i).left) ∧ (∀ i, LocallyOfFiniteType (X i).hom) ∧
          Nonempty (∀ i, Model (X i) (Y i)) := by
  refine commonFiniteModels Y ?_ D
  intro i
  obtain ⟨F, hF, _, H⟩ := individualModel (Y i) D
  exact ⟨F, hF, H⟩

theorem finiteSchemeGraph (s t : τ → ι) (a : ∀ j, Y (s j) ⟶ Y (t j))
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), (∀ i, CompactSpace (X i).left) ∧
        (∀ i, QuasiSeparatedSpace (X i).left) ∧ (∀ i, LocallyOfFiniteType (X i).hom) ∧
        ∃ (M : ∀ i, Model (X i) (Y i)) (b : ∀ j, X (s j) ⟶ X (t j)),
          ∀ j, (a j).left ≫ (M (t j)).proj = (M (s j)).proj ≫ (b j).left := by
  refine commonFiniteGraph Y ?_ s t a D
  intro i
  obtain ⟨F, hF, _, H⟩ := individualModel (Y i) D
  exact ⟨F, hF, H⟩

end Q484.Spread

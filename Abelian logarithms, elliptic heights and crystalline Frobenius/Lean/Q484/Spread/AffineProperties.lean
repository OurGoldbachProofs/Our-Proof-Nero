import Q484.Spread.AffineUnify
import Q484.Spread.Proper

open CategoryTheory AlgebraicGeometry

namespace Q484.Spread

variable {K : Type} [Field K]

namespace Model
variable {F : Type} [Field F] [Algebra F K] {X : Over (Spec (.of F))}
    {Y : Over (Spec (.of K))} (M : Model X Y)

include M

theorem compactSource [CompactSpace Y.left] : CompactSpace X.left :=
  Function.Surjective.compactSpace M.proj.continuous M.surj

theorem quasiSeparatedSource [LocallyOfFiniteType Y.hom] : QuasiSeparatedSpace X.left := by
  have : LocallyOfFiniteType X.hom := M.locallyOfFiniteType
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  infer_instance

theorem qcqs [CompactSpace Y.left] [LocallyOfFiniteType Y.hom] :
    QuasiCompact X.hom ∧ QuasiSeparated X.hom ∧ LocallyOfFiniteType X.hom := by
  have := M.compactSource
  have := M.quasiSeparatedSource
  exact ⟨inferInstance, inferInstance, M.locallyOfFiniteType⟩

end Model

theorem commonFiniteModels [CharZero K] {ι : Type*} [Finite ι]
    (Y : ι → Over (Spec (.of K))) [∀ i, CompactSpace (Y i).left]
    [∀ i, LocallyOfFiniteType (Y i).hom]
    (H : ∀ i, ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ X : Over (Spec (.of F)), Nonempty (Model X (Y i)))
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), (∀ i, CompactSpace (X i).left) ∧
        (∀ i, QuasiSeparatedSpace (X i).left) ∧ (∀ i, LocallyOfFiniteType (X i).hom) ∧
          Nonempty (∀ i, Model (X i) (Y i)) := by
  obtain ⟨E, hE, hD, X, ⟨M⟩⟩ := commonNumberField Y H D
  exact ⟨E, hE, hD, X, fun i => (M i).compactSource, fun i => (M i).quasiSeparatedSource,
    fun i => (M i).locallyOfFiniteType, ⟨M⟩⟩

end Q484.Spread

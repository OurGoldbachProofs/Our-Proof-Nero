import Q484.Spread.AffineFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Spread
noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (U : X.OpenCover)

def coverDiagram : U.I₀ ⊕ (U.I₀ × U.I₀) → Over (Spec (.of K))
  | .inl i => Over.mk (U.f i ≫ f)
  | .inr (i,j) => Over.mk (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ f)

def coverFirst (i j : U.I₀) :
    coverDiagram f U (.inr (i,j)) ⟶ coverDiagram f U (.inl i) :=
  Over.homMk (pullback.fst (U.f i) (U.f j)) rfl

def coverSecond (i j : U.I₀) :
    coverDiagram f U (.inr (i,j)) ⟶ coverDiagram f U (.inl j) :=
  Over.homMk (pullback.snd (U.f i) (U.f j))
    (pullback.condition_assoc (f := U.f i) (g := U.f j) f).symm

theorem affineCoverDescent [IsSeparated f] [LocallyOfFiniteType f]
    [Finite U.I₀] [∀ i, IsAffine (U.X i)]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ Y : U.I₀ ⊕ (U.I₀ × U.I₀) → Over (Spec (.of E)),
        (∀ i, IsAffine (Y i).left) ∧ (∀ i, LocallyOfFiniteType (Y i).hom) ∧
          Nonempty (∀ i, Model (Y i) (coverDiagram f U i)) := by
  let : ∀ i, IsAffine (coverDiagram f U i).left := by
    rintro (i | ⟨i,j⟩)
    · exact inferInstanceAs (IsAffine (U.X i))
    · have : IsAffineHom (U.f i) := IsAffineHom.of_comp (U.f i) f
      exact inferInstanceAs (IsAffine (pullback (U.f i) (U.f j)))
  let : ∀ i, LocallyOfFiniteType (coverDiagram f U i).hom := by
    rintro (i | ⟨i,j⟩)
    · exact inferInstanceAs (LocallyOfFiniteType (U.f i ≫ f))
    · exact inferInstanceAs (LocallyOfFiniteType
        (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ f))
  exact affineFamilyDescent (coverDiagram f U) D

theorem finiteCoverDescent [IsSeparated f] [LocallyOfFiniteType f] [CompactSpace X]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    let V := X.affineCover.finiteSubcover
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ Y : V.I₀ ⊕ (V.I₀ × V.I₀) → Over (Spec (.of E)),
        (∀ i, IsAffine (Y i).left) ∧ (∀ i, LocallyOfFiniteType (Y i).hom) ∧
          Nonempty (∀ i, Model (Y i) (coverDiagram f V i)) := by
  let V := X.affineCover.finiteSubcover
  let : ∀ i, IsAffine (V.X i) := fun i =>
    Scheme.isAffine_affineCover X (X.affineCover.idx i.1)
  exact affineCoverDescent f V D

end
end Q484.Spread

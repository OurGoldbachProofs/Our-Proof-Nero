import Q484.Curve.QuotientKernel
namespace Q484.Curve
open Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank MvPolynomial Module
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {a d b : ℕ} {J : Type} [Fintype J]

set_option maxHeartbeats 1000000 in
theorem quotient_generators_test (H A B Q : AbelianVariety K)
    (q : A.variety ⟶ Q.variety) [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left]
    (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (pb : IsPullback i.left H.variety.hom q.left Q.origin.left)
    (f : B.variety ⟶ Q.variety) [IsMonHom f]
    (C : A.parameters (Fin a)) (hc : A.goodParameters C)
    (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (E : Q.parameters (Fin b)) (he : Q.goodParameters E)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logA : A.points →+ (Fin a → L)) (ha : A.normalizedLog p C logA)
    (logB : B.points →+ (Fin d → L)) (hb : B.normalizedLog p D logB)
    (logQ : Q.points →+ (Fin b → L)) (hq : Q.normalizedLog p E logQ)
    (Γ : AddSubgroup A.points) (P : B.points) (hx : AlgebraicIndependent K (logB P))
    (M : Matrix (Fin b) J (MvPolynomial (Fin d) K))
    (g : J → A.points) (gen : Γ = AddSubgroup.closure (Set.range g))
    (values : ∀ j k, logQ (mapPoints A Q q (g j)) k = aeval (logB P) (M k j))
    (sub : ∀ w : lieSpace H.variety H.origin,
      algebraMap K L ∘ chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource K) i)) w ∈
        Submodule.span L (logA '' (Γ : Set A.points))) :
    let df := B.trivialExtension.coordinateMatrix D (B.trivial_goodParameters D hd)
      (E.pull f (MonObj.one_comp (X := fieldSource K) f))
    (rationalTensor Q.points (mapPoints B Q f P) ∈ Submodule.span ℚ
      (rationalTensor Q.points '' (mapPoints A Q q '' logPreimage Γ logA L)) ↔
      ∀ y : Fin d → K, finrank K (columnsAt M y) = finrank L (columnsAt M (logB P)) →
        Matrix.toLin' df y ∈ columnsAt M y) := by
  intro df
  let dq := Matrix.toLin' ((A.trivialExtension.coordinateMatrix C
    (A.trivial_goodParameters C hc) (E.pull q (MonObj.one_comp (X := fieldSource K) q))).map
    (algebraMap K L))
  refine quotient_evaluation_test A B Q q f C hc D hd E he p logA ha logB hb logQ hq
    Γ P hx M (quotient_kernel_span H A Q i q pb C hc E he _ sub) ?_
  have hv (j : J) : dq (logA (g j)) = fun k => aeval (logB P) (M k j) := by
    exact (A.normalizedLog_natural Q q C hc E he p logA ha logQ hq (g j)).symm.trans
      (funext (values j))
  rw [Submodule.map_span, Set.image_image]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx',rfl⟩
    let W := (columnsAt M (logB P)).toAddSubgroup.comap (dq.toAddMonoidHom.comp logA)
    have hw : Γ ≤ W := by
      rw [gen]
      rw [AddSubgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      change dq (logA (g j)) ∈ columnsAt M (logB P)
      rw [hv]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact hw hx'
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨g j, by rw [gen]; exact AddSubgroup.subset_closure ⟨j,rfl⟩, hv j⟩

end
end Q484.Curve


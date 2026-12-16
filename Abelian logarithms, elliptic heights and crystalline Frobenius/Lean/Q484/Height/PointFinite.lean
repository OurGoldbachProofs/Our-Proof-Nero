import Q484.Height.FiniteSplit

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

namespace Q484.Height
universe u

/-- Faithful scalar extension detects the original torsion equation on the finite layer. -/
theorem exists_finite_split_torsion {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (E : Over (Spec (.of K))) [GrpObj E] [LocallyOfFiniteType E.hom]
    {Idx : Type*} [Finite Idx] (b : Idx → fieldRows E Ω)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (N : ℕ)
    (tors : ∀ i, N • b i = 0) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      ∀ i, ∃ y, towerPoints K F Ω E y = b i ∧ N • y = 0 := by
  obtain ⟨F,hF,hn,hd,h⟩ := exists_finite_split E b D
  refine ⟨F,hF,hn,hd,fun i => ?_⟩
  obtain ⟨y,hy⟩ := h i
  refine ⟨y,hy,towerPoints_injective K F Ω E ?_⟩
  rw [map_nsmul,hy,tors,map_zero]

end Q484.Height


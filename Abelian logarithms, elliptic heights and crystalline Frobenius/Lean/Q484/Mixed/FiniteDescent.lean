import Q484.Spread.Points
import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry Q484.Readout

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (X : Over (Spec (.of K))) [GrpObj X] [LocallyOfFiniteType X.hom]

theorem finiteDescent (x : schemePoints X (Over.mk (fieldSpecMap K L))) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ x₀ : schemePoints X (Over.mk (fieldSpecMap K F)), towerPoints K F L X x₀ = x := by
  obtain ⟨F, hF, y, hy, h⟩ :=
    Q484.Spread.exists_finite_point X.hom x.toMul.left (Over.w x.toMul)
  refine ⟨F, hF, Additive.ofMul (Over.homMk y hy), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact h

/-- A common field of definition containing any specified finite intermediate field. -/
theorem finiteDescentFamily {I : Type*} [Finite I]
    (x : I → schemePoints X (Over.mk (fieldSpecMap K L)))
    (D : IntermediateField K L) [FiniteDimensional K D] :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ D ≤ F ∧
      ∃ y : I → schemePoints X (Over.mk (fieldSpecMap K F)),
        ∀ i, towerPoints K F L X (y i) = x i := by
  obtain ⟨F, hF, hD, y, h⟩ := Q484.Spread.exists_finite_points X.hom
    (fun i => (x i).toMul.left) (fun i => Over.w (x i).toMul) D
  refine ⟨F, hF, hD, fun i => Additive.ofMul (Over.homMk (y i) (h i).1), ?_⟩
  intro i
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (h i).2

end Q484.Mixed

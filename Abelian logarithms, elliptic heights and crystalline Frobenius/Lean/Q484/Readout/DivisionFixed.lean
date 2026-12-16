import Q484.Readout.SchemeGrid
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {A : AbelianVariety K}

/-- Descend the division relation before applying the Galois action. -/
theorem divisionFixed (E : VectorExtension A) (N : ℕ) (R : E.points) (Q : fieldRows E.total L)
    (hQ : N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R) :
    ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q := by
  have h : towerArrow K L Ω ≫ fieldPointArrow K L = fieldPointArrow K Ω := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K L Ω)
  have hL : N • Q = restrictPoints E.total (fieldPointArrow K L) R := by
    apply towerPoints_injective K L Ω E.total
    rw [map_nsmul, hQ]
    change Additive.ofMul (fieldPointArrow K Ω ≫ R.toMul) =
      Additive.ofMul (towerArrow K L Ω ≫ fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc, h]
  intro g
  rw [hL]
  exact smul_extendPoints g R

end Q484.Readout

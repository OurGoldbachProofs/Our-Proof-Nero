import Q484.AddSection.Charts
import Q484.AddSection.StandardSection

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
noncomputable section

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]

def sectionValueAt (s : ∀ i, standardObject A e i ⟶ E.total)
    {L : Type} [Field L] [Algebra K L] (i : I) (y : A.pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) : E.ambientPoints L :=
  Additive.ofMul (chartPull (ambientEval (e ⁻¹ᵁ U K i) y.toMul hy) ≫ s i)

theorem chartPoint_eq {L : Type} [Field L] [Algebra K L] (i : I) (y : A.pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) :
    chartPull (ambientEval (e ⁻¹ᵁ U K i) y.toMul hy) ≫ standardMap A e i = y.toMul := by
  apply Over.OverMorphism.ext
  exact ambientEval_fromSpec _ _ hy ((affine_U K i).preimage e)

theorem sectionValueAt_project (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {L : Type} [Field L] [Algebra K L] (i : I) (y : A.pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) :
    E.project _ (sectionValueAt E e s i y hy) = y := by
  apply Additive.toMul.injective
  change (chartPull (ambientEval _ y.toMul hy) ≫ s i) ≫ E.projection = y.toMul
  rw [Category.assoc, hs, chartPoint_eq]

end
end Q484.AddSection

import Q484.Geometry.Statement
import Q484.Geometry.SectionExtension

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (L : Type) [Field L] [CharZero L]
  {ρ : Type} [Fintype ρ] (D : A.parameters ρ) (x : A.points)
  (h : pointSupport A.variety x.toMul ∈ D.U)

include h in
theorem chart_extend_mem :
    (A.extend L x).toMul.left (⊥ : PrimeSpectrum L) ∈ D.U := by
  change x.toMul.left (fieldSpecMap ℚ L (⊥ : PrimeSpectrum L)) ∈ D.U
  rw [show fieldSpecMap ℚ L (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum ℚ)
    from Subsingleton.elim (α := PrimeSpectrum ℚ) _ _]
  exact h

theorem chart_extend_eval (i : ρ) :
    D.eval (A.extend L x).toMul (chart_extend_mem A L D x h) i =
      algebraMap ℚ L (D.evalK x.toMul h i) :=
  D.eval_fieldPointArrow (L := L) x.toMul (chart_extend_mem A L D x h) h i

end Q484.Rank

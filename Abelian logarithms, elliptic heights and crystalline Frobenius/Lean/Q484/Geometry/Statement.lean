import Q484.Geometry.Abelian
import Q484.Geometry.Chart
import Q484.Geometry.Lie
import Q484.Geometry.Limit
import Q484.Geometry.Translations

open CategoryTheory AlgebraicGeometry Filter Topology
namespace Q484.Geometry

noncomputable section
open scoped Classical CategoryTheory.MonObj
variable {K L : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
  [Algebra K L]

namespace AbelianVariety

variable (A : AbelianVariety K) {ρ : Type} [Fintype ρ]

abbrev origin := (0 : A.points).toMul

def cyclicDense (x : A.points) : Prop :=
  letI : TopologicalSpace A.points := schemePointZariski A.variety
  Dense (AddSubgroup.zmultiples x : Set A.points)

abbrev parameters (ρ : Type) [Fintype ρ] :=
  RegularChart A.variety A.origin ρ

def goodParameters (C : A.parameters ρ) : Prop :=
  (∀ i, C.evalK A.origin C.he i = 0) ∧
  Function.Bijective (fun D : lieSpace A.variety A.origin =>
    fun i => Lie.eval A.variety A.origin D (C.germ i))

def parameterValues (C : A.parameters ρ) (x : A.points) : ρ → L :=
  if h : pointSupport A.variety x.toMul ∈ C.U then
    fun i => algebraMap K L (C.evalK x.toMul h i)
  else 0

/-- Coordinates in the basis dual to the differentials of C. -/
def normalizedLog (p : ℕ) (C : A.parameters ρ) (log : A.points →+ (ρ → L)) : Prop :=
  ∀ x : A.points, ParameterLimit (K := L) p (A.parameterValues C) x (log x)

theorem normalizedLog_unique (p : ℕ) (C : A.parameters ρ)
    (f g : A.points →+ (ρ → L)) (hf : A.normalizedLog p C f)
    (hg : A.normalizedLog p C g) : f = g := by
  apply AddMonoidHom.ext
  intro x
  exact parameterLimit_unique (K := L) p _ x (hf x) (hg x)

end AbelianVariety

/-- Target for the abelian quotient in Theorem 1.1. K is an algebraic
closure of the rationals and L is a completed algebraic closure of Qp.
The embedding of K into L is arbitrary. Including existence prevents a
vacuous implication about normalized logarithms. -/
def allPlacesAbelianLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (g : ℕ) (C : A.parameters (Fin g)),
      A.goodParameters C →
      ∃ log : A.points →+ (Fin g → L), A.normalizedLog p C log ∧
        ∀ x : A.points, A.cyclicDense x → AlgebraicIndependent K (log x)

end
end Q484.Geometry


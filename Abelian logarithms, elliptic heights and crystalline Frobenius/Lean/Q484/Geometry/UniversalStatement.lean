import Q484.Geometry.Statement
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry Filter Topology
namespace Q484.Geometry

noncomputable section
open scoped Classical CategoryTheory.MonObj
variable {K L : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
  [Algebra K L]

namespace VectorExtension
variable {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]

abbrev origin := (0 : E.points).toMul

abbrev parameters (ρ : Type) [Fintype ρ] :=
  RegularChart E.total E.origin ρ

def goodParameters (C : E.parameters ρ) : Prop :=
  (∀ i, C.evalK E.origin C.he i = 0) ∧
  Function.Bijective (fun D : lieSpace E.total E.origin =>
    fun i => Lie.eval E.total E.origin D (C.germ i))

def parameterValues (C : E.parameters ρ) (x : E.points) : ρ → L :=
  if h : pointSupport E.total x.toMul ∈ C.U then
    fun i => algebraMap K L (C.evalK x.toMul h i)
  else 0

/-- Coordinates in the basis dual to the differentials of C. -/
def normalizedLog (p : ℕ) (C : E.parameters ρ) (log : E.points →+ (ρ → L)) : Prop :=
  ∀ x : E.points, ParameterLimit (K := L) p (E.parameterValues C) x (log x)

theorem normalizedLog_unique (p : ℕ) (C : E.parameters ρ)
    (f g : E.points →+ (ρ → L)) (hf : E.normalizedLog p C f)
    (hg : E.normalizedLog p C g) : f = g := by
  apply AddMonoidHom.ext
  intro x
  exact parameterLimit_unique (K := L) p _ x (hf x) (hg x)


end VectorExtension

/-- Target of the universal-extension assertion of Theorem 1.1,
including existence of the lift and the normalized logarithm. -/
def allPlacesUniversalLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      Function.Surjective (E.project (fieldSource K)) ∧
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
        ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            AlgebraicIndependent K (log x)

end
end Q484.Geometry


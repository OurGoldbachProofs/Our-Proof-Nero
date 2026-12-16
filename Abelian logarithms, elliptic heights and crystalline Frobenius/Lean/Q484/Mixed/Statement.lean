import Q484.Geometry.UniversalStatement
import Q484.Geometry.Statement
import Q484.Mixed.Independence
import Q484.Mixed.NormalizedLog

namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj

def allPlacesMixedLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      Function.Surjective (E.project (fieldSource K)) ∧
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
        ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              AlgebraicIndependent K (Sum.elim (log x) (fun i => (f (a i)).toAdd))

def allPlacesMixedAbelianLogarithm : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (A : AbelianVariety K) (g : ℕ) (C : A.parameters (Fin g)),
      A.goodParameters C →
      ∃ log : A.points →+ (Fin g → L), A.normalizedLog p C log ∧
        ∀ x : A.points, A.cyclicDense x →
          ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
          ∀ a : T → Kˣ, independentModP u a →
          ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
            AlgebraicIndependent K (Sum.elim (log x) (fun i => (f (a i)).toAdd))

end Q484.Mixed

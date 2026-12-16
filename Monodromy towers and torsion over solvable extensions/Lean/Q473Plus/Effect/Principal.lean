import Q473Plus.Effect.Realization
import Q473Plus.Effect.LiftCriterion
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
open scoped Matrix
variable {R V : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P : ℕ}

theorem principal_det
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (adj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (z : R) (s : PolarPrime P) : (rep (pullbackMatrix z s)).det = 1 := by
  have h := realization_det s z (rep (actionMatrix (shearAction z s))) (act _)
  unfold pullbackMatrix
  rw [map_mul, map_mul LinearMap.det, adj, h, mul_one]

end Q473Plus.Effect.Coleman

import Q484.HeightGrid.OrbitTower
import Q484.HeightGrid.OrbitDifferent

namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Division

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

theorem orbit_different_bound (T : Finset ℕ) : fwDifferentBound K L T := by
  refine orbit_fw_of_span K L T ?_
  intro hgal _ hu
  letI : IsGalois K L := hgal
  exact orbit_different_dvd K L T hu

theorem orbit_all_different_bound :
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (T : Finset ℕ),
      fwDifferentBound K F T := by
  intro F _ _ _ T
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  exact orbit_different_bound K F T

theorem orbit_division_cost [IsGalois K L] (S : Finset ℕ) (N b : ℕ) (hN : 0 < N)
    (hd : Module.finrank K L ≤ N ^ b) (hS : ∀ q ∈ S, Nat.Prime q)
    (hu : unramifiedOutside K L (S ∪ N.primeFactors)) :
    (Module.finrank ℚ L : ℝ) + rootDiscr L ≤ divisionBoundConstant K S * (N : ℝ) ^ (b + 1) :=
  division_bound_of_unramified K L S N b hN hd inferInstance hS hu
    (orbit_different_bound K L _)

end Q484.Height

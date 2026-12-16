import Q473Plus.Volume.LocalCorrection
import Q473Plus.Volume.NormalTest
import Q473Plus.Volume.SchemeFrames

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U]

theorem correction_germ {m : ℕ} (b : X.functionFieldˣ) (z : X.functionField)
    (den num : Γ(X, U)) (hne : den ≠ 0)
    (relation : z * X.germToFunctionField U den =
      (↑b : X.functionField) ^ m * X.germToFunctionField U num)
    (P : Ideal Γ(X, U)) [P.IsPrime]
    (C : LocalCorrection (Localization.AtPrime P) m
      (algebraMap Γ(X, U) (Localization.AtPrime P) den)
      (algebraMap Γ(X, U) (Localization.AtPrime P) num)) :
    ∃ d ∉ P, ∃ y : Γ(X, U), z * X.germToFunctionField U d =
      (↑b : X.functionField) ^ m * X.germToFunctionField U y := by
  obtain ⟨d, hd, y, hy⟩ := clear_local_denominator P den num C.dvd
  refine ⟨d, hd, y, ?_⟩
  have hn : X.germToFunctionField U den ≠ 0 := by
    intro h
    exact hne (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  calc
    _ = (z * X.germToFunctionField U den) * X.germToFunctionField U d := by ring
    _ = (↑b : X.functionField) ^ m * X.germToFunctionField U (d * num) := by
      rw [relation, map_mul]; ring
    _ = _ := by rw [hy, map_mul]; ring

end Q473Plus.Volume.Cartier

import Q473Plus.Volume.CorrectionGerm

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U]

theorem change_local_denominator {m : ℕ} (b : X.functionFieldˣ) (z : X.functionField)
    (den num a c : Γ(X, U)) (hne : den ≠ 0)
    (relation : z * X.germToFunctionField U den =
      (↑b : X.functionField) ^ m * X.germToFunctionField U num)
    (cross : den * c = a * num) :
    z * X.germToFunctionField U a = (↑b : X.functionField) ^ m * X.germToFunctionField U c := by
  have hn : X.germToFunctionField U den ≠ 0 := by
    intro h
    exact hne (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  calc
    _ = (z * X.germToFunctionField U den) * X.germToFunctionField U a := by ring
    _ = (↑b : X.functionField) ^ m * X.germToFunctionField U (a * num) := by
      rw [relation, map_mul]; ring
    _ = _ := by rw [← cross, map_mul]; ring

theorem regular_of_cross_correction {m : ℕ} (b : X.functionFieldˣ) (z : X.functionField)
    (den num a c : Γ(X, U)) (hne : den ≠ 0) (ha : a ≠ 0)
    (relation : z * X.germToFunctionField U den =
      (↑b : X.functionField) ^ m * X.germToFunctionField U num)
    (cross : den * c = a * num)
    (P : Ideal Γ(X, U)) [P.IsPrime]
    (C : LocalCorrection (Localization.AtPrime P) m
      (algebraMap Γ(X, U) (Localization.AtPrime P) a)
      (algebraMap Γ(X, U) (Localization.AtPrime P) c)) :
    ∃ d ∉ P, ∃ y : Γ(X, U), z * X.germToFunctionField U d =
      (↑b : X.functionField) ^ m * X.germToFunctionField U y :=
  correction_germ X b z a c ha
    (change_local_denominator X b z den num a c hne relation cross) P C

end Q473Plus.Volume.Cartier

import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme) [AlgebraicGeometry.IsIntegral X]
    {U V W : X.Opens} [Nonempty U] [Nonempty V] [Nonempty W]

theorem overlap_germ (h : W ≤ U) (s : Γ(X, U)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE h).op s) =
      X.germToFunctionField U s := by
  unfold Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem scheme_transition (l : W ≤ U) (r : W ≤ V)
    (a : Γ(X, W)ˣ) (u v : X.functionFieldˣ)
    (ha : (↑u : X.functionField) * X.germToFunctionField W a = ↑v)
    (s : Γ(X, U)) (t : Γ(X, V)) :
    X.presheaf.map (homOfLE l).op s = ↑a * X.presheaf.map (homOfLE r).op t ↔
    (↑u : X.functionField) * X.germToFunctionField U s =
      ↑v * X.germToFunctionField V t := by
  rw [← (X.germToFunctionField_injective W).eq_iff, map_mul, overlap_germ, overlap_germ,
    ← ha, mul_assoc]
  exact ⟨fun h => congrArg ((↑u : X.functionField) * ·) h,
    fun h => mul_left_cancel₀ u.ne_zero h⟩

end Q473Plus.Volume.Cartier

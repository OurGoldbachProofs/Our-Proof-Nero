import Q473Plus.Effect.BlockDet

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {X : Type*} [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]

theorem det_core (p : ℕ) (Z : X →+ X) :
    (polarCore p Z).toRatLinearMap.det = ((p:ℚ)^2) ^ finrank ℚ X := by
  let id : Module.End ℚ X := LinearMap.id
  have h : ∀ x : X × X, (polarCore p Z).toRatLinearMap x =
      (id x.1, Z.toRatLinearMap x.1 + ((p:ℚ)^2 • id) x.2) := by
    intro x
    change (x.1, Z x.1 + (p^2 : ℕ) • x.2) = (x.1, Z x.1 + (p:ℚ)^2 • x.2)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [det_lower _ _ _ _ h, LinearMap.det_smul]
  simp [id]

theorem det_polar (p : ℕ) (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X) :
    (polarT hp a c Z).toLinearMap.det = 1 := by
  have h : (polarT hp a c Z).toLinearMap =
      (p : ℚ)⁻¹ • ((polarMix a c).toRatLinearMap.comp (polarCore p Z).toRatLinearMap) := by
    apply LinearMap.ext
    intro x
    rfl
  rw [h, LinearMap.det_smul, LinearMap.det_comp, det_mix, det_core, one_mul,
    Module.finrank_prod, ← two_mul, ← pow_mul, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp))

end Q473Plus.Effect.Coleman

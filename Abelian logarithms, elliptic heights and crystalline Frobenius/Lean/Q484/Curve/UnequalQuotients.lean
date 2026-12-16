import Q484.Curve.Blocks

namespace Q484.Curve
open Module

theorem large_block_identifies_ground
    {D S M U : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring S] [Nontrivial S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (ι : D →ₐ[ℚ] S) (p : M →ₗ[ℚ] U) (hp : Function.Surjective p)
    {g n a : ℕ} (hm : finrank ℚ M = 2*g)
    (hmax : g*n < a * finrank ℚ D)
    (hcol : a * finrank ℚ S ≤ finrank ℚ U * n) :
    Function.Bijective ι ∧ g < finrank ℚ U := by
  letI : Module D S := Module.compHom S ι.toRingHom
  haveI : IsScalarTower ℚ D S := by
    constructor
    intro r x y
    change ι (r • x) * y = r • (ι x * y)
    rw [map_smul, smul_mul_assoc]
  have he := Module.finrank_mul_finrank ℚ D S
  have hb := LinearMap.finrank_le_finrank_of_surjective hp
  rw [hm] at hb
  have ht : 0 < finrank D S := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at he
    exact (ne_of_gt (Module.finrank_pos (R := ℚ) (M := S))) he.symm
  obtain ⟨heq,hu⟩ := blocks_large_quotient ht hmax (by rw [he]; exact hcol) hb
  rw [heq,mul_one] at he
  exact ⟨⟨ι.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ι.toLinearMap) he).mp ι.injective⟩,hu⟩

/-- Distinct coefficients on two large quotients would give a separator
by subtracting one coefficient and normalizing the difference. -/
theorem large_blocks_common_coefficient
    {D E S T M U V : Type*} [DivisionRing D] [Algebra ℚ D]
    [Ring E] [Algebra ℚ E] [Ring S] [Algebra ℚ S] [Ring T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ι : D →ₐ[ℚ] E) (r : E →ₐ[ℚ] S) (s : E →ₐ[ℚ] T)
    (p : M →ₗ[ℚ] U) (q : M →ₗ[ℚ] V)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (zero : ∀ e, r e = 0 → ∀ x : M, p (e • x) = 0)
    (one : ∀ e, s e = 1 → ∀ x : M, q (e • x) = q x)
    {g : ℕ} (hm : finrank ℚ M = 2*g) (hu : g < finrank ℚ U) (hv : g < finrank ℚ V)
    (x : E) (a b : D) (ha : r x = r (ι a)) (hb : s x = s (ι b)) : a = b := by
  by_contra h
  let e := ι (b-a)⁻¹ * (x - ι a)
  have hr : r e = 0 := by unfold e; rw [map_mul,map_sub,ha,sub_self,mul_zero]
  have hs : s e = 1 := by
    unfold e
    rw [map_mul,map_sub,hb,← map_sub,← map_sub,← map_mul,← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), map_one,map_one]
  exact blocks_no_separator p q hp hq hm hu hv (fun y => e • y) (zero e hr) (one e hs)

end Q484.Curve

import Q484.Rank.Tensor

namespace Q484.Rank

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]

noncomputable def rationalLift (f : G →+ V) : TensorProduct ℤ ℚ G →ₗ[ℚ] V :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℚ (G →ₗ[ℤ] V) f.toIntLinearMap)

@[simp] theorem rationalLift_apply (f : G →+ V) (x : G) :
    rationalLift f (rationalTensor G x) = f x := by
  change (1 : ℚ) • f x = f x
  exact one_smul ℚ _

theorem rationalLift_injective {P : Type*} [AddCommGroup P] (e : G →+ P)
    (he : Function.Injective e) :
    Function.Injective (rationalLift ((rationalTensor P).comp e)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, ha, y, hy⟩ := rationalTensor_denominator x
  have hz := congrArg (rationalLift ((rationalTensor P).comp e)) hy
  rw [map_zsmul, hx, smul_zero, rationalLift_apply, AddMonoidHom.comp_apply] at hz
  obtain ⟨b, hb, hby⟩ := (rationalTensor_eq_zero_iff (e y)).mp hz.symm
  have hty : rationalTensor G y = 0 := by
    apply (rationalTensor_eq_zero_iff y).mpr
    refine ⟨b, hb, he ?_⟩
    rw [map_zsmul, hby, map_zero]
  rw [hty, ← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast ha)

end Q484.Rank


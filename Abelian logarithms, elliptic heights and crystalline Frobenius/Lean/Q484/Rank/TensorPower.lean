import Mathlib

namespace Q484.Rank
open scoped TensorProduct Classical

variable (K : Type*) [Field K] [Algebra ℚ K]
    {I V W : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (T : (I → V) ≃ₗ[ℚ] W)

noncomputable def tensorPower :
    (I → K ⊗[ℚ] V) ≃ₗ[K] (K ⊗[ℚ] W) :=
  (TensorProduct.piRight ℚ K K (fun _ : I => V)).symm.trans
    (LinearEquiv.baseChange ℚ K _ _ T)

theorem tensorPower_tmul (a : K) (v : I → V) :
    tensorPower K T (fun i => a ⊗ₜ[ℚ] v i) = a ⊗ₜ[ℚ] T v := by
  rw [tensorPower, LinearEquiv.trans_apply, TensorProduct.piRight_symm_apply]
  rfl

@[simp] theorem tensorPower_one (v : I → V) :
    tensorPower K T (fun i => (1 : K) ⊗ₜ[ℚ] v i) = (1 : K) ⊗ₜ[ℚ] T v :=
  tensorPower_tmul K T 1 v

end Q484.Rank

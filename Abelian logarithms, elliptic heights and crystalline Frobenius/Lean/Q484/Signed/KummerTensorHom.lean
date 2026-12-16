import Q484.Signed.KummerDualBase

namespace Q484.Signed
open scoped TensorProduct

variable (P D : Type*) [AddCommGroup P] [AddCommGroup D]

/-- Tensor–Hom adjunction for characters with values in the rational circle. -/
noncomputable def kummerTensorHom :
    KummerChar (P ⊗[ℤ] D) ≃+ (P →ₗ[ℤ] KummerChar D) where
  toFun χ :=
    (show P →+ KummerChar D from
      { toFun := fun x =>
          { toFun := fun y => χ (x ⊗ₜ[ℤ] y)
            map_zero' := by simp
            map_add' := by intro y z; rw [TensorProduct.tmul_add, map_add] }
        map_zero' := by ext y; simp
        map_add' := by intro x z; ext y; simp [TensorProduct.add_tmul] }).toIntLinearMap
  invFun f :=
    (TensorProduct.lift (show P →ₗ[ℤ] D →ₗ[ℤ] AddCircle (1 : ℚ) from
      (show P →+ (D →ₗ[ℤ] AddCircle (1 : ℚ)) from
        { toFun := fun x => (f x).toIntLinearMap
          map_zero' := by ext y; simp
          map_add' := by intro x z; ext y; simp }).toIntLinearMap)).toAddMonoidHom
  left_inv χ := by
    apply AddMonoidHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv f := by
    apply LinearMap.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    rfl
  map_add' χ ψ := by
    apply LinearMap.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    rfl

@[simp] theorem kummerTensorHom_apply (χ : KummerChar (P ⊗[ℤ] D)) (x : P) (y : D) :
    kummerTensorHom P D χ x y = χ (x ⊗ₜ[ℤ] y) := rfl

@[simp] theorem kummerTensorHom_symm_tmul (f : P →ₗ[ℤ] KummerChar D) (x : P) (y : D) :
    (kummerTensorHom P D).symm f (x ⊗ₜ[ℤ] y) = f x y := rfl

end Q484.Signed

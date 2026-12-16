import Q484.Rank.TensorPower

namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section

variable (L : Type*) [Field L] [Algebra ℚ L]
  {I G : Type*} [Fintype I] [AddCommGroup G] (e : I → ℕ)
  {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
  (T : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (∀ i, Fin (e i) → M i))

def stackedIsogeny :
    (L ⊗[ℤ] G) ≃ₗ[L] (∀ i, Fin (e i) → L ⊗[ℚ] M i) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ L L G).symm.trans
    ((LinearEquiv.baseChange ℚ L _ _ T).trans
      ((TensorProduct.piRight ℚ L L (fun i => Fin (e i) → M i)).trans
        (LinearEquiv.piCongrRight fun i =>
          TensorProduct.piRight ℚ L L (fun _ : Fin (e i) => M i))))

theorem stackedIsogeny_one (x : G) (i : I) (c : Fin (e i)) :
    stackedIsogeny L e T ((1 : L) ⊗ₜ[ℤ] x) i c =
      (1 : L) ⊗ₜ[ℚ] T ((1 : ℚ) ⊗ₜ[ℤ] x) i c := by
  rw [stackedIsogeny, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
  rfl

end
end Q484.Curve

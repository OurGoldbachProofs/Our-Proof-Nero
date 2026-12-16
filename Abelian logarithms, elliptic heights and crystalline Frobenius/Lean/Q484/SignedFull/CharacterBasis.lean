import Q484.Rank.Tensor

namespace Q484.Signed
open Q484.Rank Module
open scoped TensorProduct

theorem character_basis {A ι : Type*} [AddCommGroup A]
    (b : Basis ι ℤ (A ⧸ Submodule.torsion ℤ A))
    (v : ι → A) (hv : ∀ j, (Submodule.torsion ℤ A).mkQ (v j) = b j) :
    LinearIndependent ℚ (fun j => rationalTensor A (v j)) := by
  let f := (Submodule.torsion ℤ A).mkQ.baseChange ℚ
  apply LinearIndependent.of_comp f
  have he : f ∘ (fun j => rationalTensor A (v j)) = (b.baseChange ℚ : ι → _) := by
    funext j
    change (Submodule.torsion ℤ A).mkQ.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] v j) = _
    rw [LinearMap.baseChange_tmul,hv,Basis.baseChange_apply]
  rw [he]
  exact (b.baseChange ℚ).linearIndependent

end Q484.Signed

import Q484.Rank.Tensor

namespace Q484.Curve
open Q484.Rank
open scoped TensorProduct

theorem rationalLieModule {S V D : Type*} [Ring S] [AddCommGroup V] [Module ℚ V]
    [DivisionRing D] [Algebra ℚ D] (r₀ : S →+* Module.End ℚ V)
    (R : (ℚ ⊗[ℤ] S) ≃ₐ[ℚ] D) :
    ∃ (_ : Module D V), IsScalarTower ℚ D V ∧
      ∀ (s : S) (v : V), R (rationalTensor S s) • v = r₀ s v := by
  let r : (ℚ ⊗[ℤ] S) →ₐ[ℚ] Module.End ℚ V :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ (Module.End ℚ V)) r₀.toIntAlgHom
      (fun a b => Algebra.commutes a (r₀ b))
  have hr (s : S) : r (rationalTensor S s) = r₀ s := by
    exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ (Module.End ℚ V))
      r₀.toIntAlgHom (fun a b => Algebra.commutes a (r₀ b)) 1 s).trans
      (by rw [map_one,one_mul]; rfl)
  letI : Module D V := Module.compHom V (r.comp R.symm.toAlgHom).toRingHom
  refine ⟨inferInstance, ?_, ?_⟩
  · constructor
    intro q d v
    change r (R.symm (q • d)) v = q • r (R.symm d) v
    rw [map_smul, map_smul] <;> rfl
  · intro s v
    change r (R.symm (R (rationalTensor S s))) v = _
    rw [R.symm_apply_apply, hr]

end Q484.Curve

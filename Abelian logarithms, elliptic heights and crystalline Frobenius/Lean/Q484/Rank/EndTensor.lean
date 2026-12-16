import Q484.Rank.Tensor

namespace Q484.Rank

noncomputable section

variable (S G : Type*) [Ring S] [AddCommGroup G] [Module S G]

def endTensorAction :
    TensorProduct ℤ ℚ S →ₐ[ℚ] Module.End ℚ (TensorProduct ℤ ℚ G) :=
  (LinearMap.tensorProductEnd ℤ ℚ G).comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
      (Algebra.lsmul ℤ ℤ G : S →ₐ[ℤ] Module.End ℤ G))

@[reducible] def endTensorModule :
    Module (TensorProduct ℤ ℚ S) (TensorProduct ℤ ℚ G) :=
  Module.compHom _ (endTensorAction S G).toRingHom

attribute [local instance] endTensorModule

variable {S G}

theorem endTensor_smul (s : S) (x : G) :
    rationalTensor S s • rationalTensor G x = rationalTensor G (s • x) := by
  change (1 : ℚ) • rationalTensor G (s • x) = _
  exact one_smul ℚ _

theorem endTensor_zsmul (d : TensorProduct ℤ ℚ S) (n : ℤ) (s : S)
    (hn : n • d = rationalTensor S s) (x : G) :
    n • (d • rationalTensor G x) = rationalTensor G (s • x) := by
  rw [← smul_assoc, hn, endTensor_smul]

end

end Q484.Rank

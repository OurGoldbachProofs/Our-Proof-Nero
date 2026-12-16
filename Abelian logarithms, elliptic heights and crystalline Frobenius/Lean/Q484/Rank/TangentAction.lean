import Q484.Rank.Tensor

namespace Q484.Rank
noncomputable section

variable {S V : Type*} [Ring S] [AddCommGroup V] [Module ℚ V]
  (f : S →+* Module.End ℚ V)

def tangentAction : TensorProduct ℤ ℚ S →ₐ[ℚ] Module.End ℚ V :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (Module.End ℚ V)) f.toIntAlgHom
    (fun a b => Algebra.commutes a (f b))

theorem tangentAction_integral (s : S) :
    tangentAction f (rationalTensor S s) = f s := by
  change tangentAction f (TensorProduct.tmul ℤ (1 : ℚ) s) = _
  exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ (Module.End ℚ V))
    f.toIntAlgHom (fun a b => Algebra.commutes a (f b)) 1 s).trans
    (by rw [map_one, one_mul]; rfl)

@[reducible] def tangentModule : Module (TensorProduct ℤ ℚ S) V :=
  Module.compHom _ (tangentAction f).toRingHom

theorem tangentTower :
    letI := tangentModule f
    IsScalarTower ℚ (TensorProduct ℤ ℚ S) V := by
  letI := tangentModule f
  constructor
  intro q d x
  change tangentAction f (q • d) x = q • tangentAction f d x
  rw [map_smul]
  rfl

variable (K : Type*) [Field K] [CharZero K] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

def tangentExtension (t : S →+* Module.End ℚ (ρ → ℚ)) :
    TensorProduct ℤ ℚ S →+ Module.End K (ρ → K) where
  toFun d := Matrix.toLin' ((LinearMap.toMatrix' (tangentAction t d)).map (algebraMap ℚ K))
  map_zero' := by
    rw [map_zero, map_zero]
    have h : (0 : Matrix ρ ρ ℚ).map (algebraMap ℚ K) = 0 := by ext; simp
    rw [h, map_zero]
  map_add' d e := by
    rw [map_add, map_add, ← map_add Matrix.toLin']
    congr 1
    ext
    simp

theorem tangentExtension_apply (t : S →+* Module.End ℚ (ρ → ℚ))
    (d : TensorProduct ℤ ℚ S) (v : ρ → ℚ) :
    tangentExtension K t d (fun i => algebraMap ℚ K (v i)) =
      fun i => algebraMap ℚ K (tangentAction t d v i) := by
  change ((LinearMap.toMatrix' (tangentAction t d)).map (algebraMap ℚ K)).mulVec
      (fun i => algebraMap ℚ K (v i)) = _
  conv_rhs => rw [← LinearMap.toMatrix'_mulVec (tangentAction t d) v]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

end
end Q484.Rank

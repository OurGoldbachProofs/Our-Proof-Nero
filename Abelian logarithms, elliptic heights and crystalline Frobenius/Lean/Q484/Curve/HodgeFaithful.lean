import Q484.Curve.HodgeAction

namespace Q484.Curve
open Module
open scoped TensorProduct
set_option maxHeartbeats 1600000

theorem hodgeFaithful (R M : Type*) [Ring R] [Algebra ℚ R] [AddCommGroup M]
    [Module ℚ M] [FiniteDimensional ℚ M] [Module R M] [IsScalarTower ℚ R M]
    (faith : ∀ u v : R, (∀ x : M, u • x = v • x) → u = v) :
    Function.Injective (hodgeAction R M) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := R) b
  let g := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  have coeff (z : ℂ ⊗[ℚ] R) (x : M) (i) :
      g (hodgeAction R M z ((1 : ℂ) ⊗ₜ[ℚ] x)) i = e z i • x := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hu,hv,add_smul]
    | tmul c r =>
      rw [hodgeAction_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [g,e,TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,smul_assoc]
  intro u v huv
  apply e.injective
  apply Finsupp.ext
  intro i
  apply faith
  intro x
  rw [← coeff, ← coeff, huv]

end Q484.Curve

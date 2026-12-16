import Mathlib

namespace Q484.Curve
open scoped TensorProduct
noncomputable section

variable {F S V : Type*} [Field F] [CharZero F] [Ring S] [AddCommGroup V] [Module F V]
  (r : S →+* Module.End F V)

local instance endRatAlgebra : Algebra ℚ (Module.End F V) :=
  Algebra.compHom (Module.End F V) (algebraMap ℚ F)

local instance endRatTower : IsScalarTower ℚ F (Module.End F V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def rationalDifferential : ℚ ⊗[ℤ] S →ₐ[ℚ] Module.End F V :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (Module.End F V)) r.toIntAlgHom
    (fun a b => Algebra.commutes a (r b))

theorem rationalDifferential_apply (s : S) :
    rationalDifferential r ((1 : ℚ) ⊗ₜ[ℤ] s) = r s := by
  exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ (Module.End F V))
    r.toIntAlgHom (fun a b => Algebra.commutes a (r b)) 1 s).trans
    (by rw [map_one,one_mul]; rfl)
def fieldDifferential : F ⊗[ℚ] (ℚ ⊗[ℤ] S) →ₐ[F] Module.End F V :=
  Algebra.TensorProduct.lift (Algebra.ofId F (Module.End F V)) (rationalDifferential r)
    (fun a b => Algebra.commutes a (rationalDifferential r b))

theorem fieldDifferential_apply (s : S) :
    fieldDifferential r ((1 : F) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] s)) = r s := by
  exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId F (Module.End F V))
    (rationalDifferential r) (fun a b => Algebra.commutes a (rationalDifferential r b))
    1 ((1 : ℚ) ⊗ₜ[ℤ] s)).trans (by rw [map_one,one_mul,rationalDifferential_apply])

end
end Q484.Curve

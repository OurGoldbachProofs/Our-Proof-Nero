import Q484.Geometry.Augmentation
import Mathlib

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.TangentBase
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable {K : Type*} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (L : Type*) [Field L] [Algebra K L] (v : lieSpace A e)

def dualScalar : Lie.localRing A e →+* DualNumber L :=
  let d : Derivation K (Lie.localRing A e) K := v
  let b := (algebraMap K L).comp (Lie.augmentation A e)
  { toFun := fun a => (b a, algebraMap K L (d a))
    map_zero' := TrivSqZeroExt.ext (map_zero b) (by
      change algebraMap K L (d 0) = 0
      rw [map_zero, map_zero])
    map_one' := TrivSqZeroExt.ext (map_one b) (by
      change algebraMap K L (d 1) = 0
      rw [d.map_one_eq_zero, map_zero])
    map_add' := fun a c => TrivSqZeroExt.ext (map_add b a c) (by
      change algebraMap K L (d (a+c)) = algebraMap K L (d a) + algebraMap K L (d c)
      rw [map_add, map_add])
    map_mul' := fun a c => TrivSqZeroExt.ext (map_mul b a c) (by
      change algebraMap K L (d (a*c)) =
        algebraMap K L (Lie.augmentation A e a) * algebraMap K L (d c) +
        algebraMap K L (d a) * algebraMap K L (Lie.augmentation A e c)
      rw [← map_mul, ← map_mul, ← map_add, d.leibniz, mul_comm (d a)]
      rfl) }

theorem dualScalar_fst (a : Lie.localRing A e) :
    (dualScalar L v a).fst = algebraMap K L (Lie.augmentation A e a) := rfl

theorem dualScalar_snd (a : Lie.localRing A e) :
    (dualScalar L v a).snd = algebraMap K L (Lie.eval A e v a) := rfl

theorem dualScalar_constants (k : K) :
    dualScalar L v (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k) := by
  apply TrivSqZeroExt.ext
  · rw [dualScalar_fst, Lie.augmentation_constants]
    rfl
  · let d : Derivation K (Lie.localRing A e) K := v
    change algebraMap K L (d (algebraMap K (Lie.localRing A e) k)) = 0
    rw [d.map_algebraMap, map_zero]

end
end Q484.TangentBase

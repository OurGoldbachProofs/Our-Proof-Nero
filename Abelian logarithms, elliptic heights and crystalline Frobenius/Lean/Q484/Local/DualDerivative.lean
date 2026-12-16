import Q484.Geometry.Lie
import Mathlib

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local
noncomputable section

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable {K : Type*} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}

/-- The local point of the dual numbers associated with the tangent vector. -/
def lieDualPoint (v : lieSpace A e) : Lie.localRing A e →+* DualNumber K where
  toFun a := (Lie.augmentation A e a, Lie.eval A e v a)
  map_zero' := by
    let d : Derivation K (Lie.localRing A e) K := v
    exact TrivSqZeroExt.ext (map_zero (Lie.augmentation A e)) (map_zero d)
  map_one' := by
    let d : Derivation K (Lie.localRing A e) K := v
    exact TrivSqZeroExt.ext (map_one (Lie.augmentation A e)) d.map_one_eq_zero
  map_add' a b := by
    let d : Derivation K (Lie.localRing A e) K := v
    exact TrivSqZeroExt.ext (map_add (Lie.augmentation A e) a b) (map_add d a b)
  map_mul' a b := by
    let d : Derivation K (Lie.localRing A e) K := v
    refine TrivSqZeroExt.ext (map_mul (Lie.augmentation A e) a b) ?_
    change d (a*b) = Lie.augmentation A e a * d b + d a * Lie.augmentation A e b
    rw [d.leibniz, mul_comm (d a)] <;> rfl

variable {R : Type*} [CommRing R] [Algebra K R]

/-- A first-order motion reducing to the identity defines a regular
derivation on the entire chart. -/
def dualDerivative (F : R →ₐ[K] DualNumber R) (h : ∀ f, (F f).fst = f) :
    Derivation K R R where
  toFun f := (F f).snd
  map_add' a b := by rw [map_add] <;> rfl
  map_smul' a x := by rw [map_smul] <;> rfl
  map_one_eq_zero' := by
    change (F 1).snd = 0
    rw [map_one] <;> rfl
  leibniz' a b := by
    change (F (a*b)).snd = a * (F b).snd + b * (F a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, h, h]
    change a * (F b).snd + (F a).snd * b = a * (F b).snd + b * (F a).snd
    rw [mul_comm (F a).snd]

theorem dualDerivative_reg {σ T : Type*} (X : σ → R)
    (ev : T → R →ₐ[K] K) (pull : T → R →+* Lie.localRing A e)
    (v : lieSpace A e) (F : R →ₐ[K] DualNumber R)
    (h : ∀ f, (F f).fst = f)
    (compat : ∀ t f, ev t (F f).snd = (lieDualPoint v (pull t f)).snd) :
    ∀ i, ∃ g : R, ∀ t, ev t g = Lie.eval A e v (pull t (X i)) :=
  fun i => ⟨dualDerivative F h (X i), fun t => compat t (X i)⟩

end
end Q484.Local

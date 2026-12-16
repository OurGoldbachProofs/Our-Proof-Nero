import Mathlib

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (W : WeierstrassCurve.Affine R)

theorem trace_transport_u_lift (x y : A) (h : (W.map (algebraMap R A)).Equation x y) :
    ∃ f : W.CoordinateRing →ₐ[R] A, f (AdjoinRoot.of W.polynomial X) = x ∧
      f (AdjoinRoot.root W.polynomial) = y := by
  have he : W.polynomial.eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom y = 0 := by
    simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    change y^2 + aeval x (C W.a₁ * X + C W.a₃) * y -
      aeval x (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) = 0
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,add_mul,← add_assoc]
    exact ((W.map (algebraMap R A)).equation_iff' _ _).mp h
  exact ⟨AdjoinRoot.liftAlgHom W.polynomial (aeval x) y he,
    (AdjoinRoot.liftAlgHom_of W.polynomial (aeval x) y he X).trans (aeval_X x),
    AdjoinRoot.liftAlgHom_root W.polynomial (aeval x) y he⟩

theorem trace_transport_u_ext (f g : W.CoordinateRing →ₐ[R] A)
    (hx : f (AdjoinRoot.of W.polynomial X) = g (AdjoinRoot.of W.polynomial X))
    (hy : f (AdjoinRoot.root W.polynomial) = g (AdjoinRoot.root W.polynomial)) : f = g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

theorem trace_transport_u_tower {T : Type*} [CommRing T] [Algebra A T]
    [Algebra R T] [IsScalarTower R A T] (x y : T)
    (h : ((W.map (algebraMap R A)).map (algebraMap A T)).Equation x y) :
    (W.map (algebraMap R T)).Equation x y := by
  simpa only [Affine.equation_iff, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    ← IsScalarTower.algebraMap_apply R A T] using h

end Q484.Crystal

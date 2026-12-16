import Q484.Crystal.PDLocGen

namespace Q484.Crystal
open Polynomial
variable {B L : Type*} [CommRing B] [Field L]

theorem traceLocalizationEval (i : B →+* L) (W : WeierstrassCurve.Affine B)
    (d : W.CoordinateRing) (A : Type*) [CommRing A] [Algebra B A]
    [Algebra W.CoordinateRing A] [IsScalarTower B W.CoordinateRing A]
    [IsLocalization.Away d A] (x y : L) (h : (W.map i).Equation x y) :
    ∃ v : W.CoordinateRing →+* L,
      (∀ c : B, v (algebraMap B W.CoordinateRing c) = i c) ∧
      v (AdjoinRoot.of W.polynomial X) = x ∧ v (AdjoinRoot.root W.polynomial) = y ∧
      (v d ≠ 0 → ∃ f : A →+* L, (∀ c : B, f (algebraMap B A c) = i c) ∧
        f (pdLocX W A) = x ∧ f (pdLocY W A) = y) := by
  letI : Algebra B L := i.toAlgebra
  have he : W.polynomial.eval₂ (aeval x : B[X] →ₐ[B] L).toRingHom y = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
      eval₂_pow,eval₂_X,eval₂_C]
    change y^2 + aeval x (C W.a₁ * X + C W.a₃) * y -
      aeval x (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) = 0
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,add_mul,← add_assoc]
    exact ((W.map i).equation_iff' _ _).mp h
  let v := AdjoinRoot.liftAlgHom W.polynomial (aeval x) y he
  have hx : v (AdjoinRoot.of W.polynomial X) = x :=
    (AdjoinRoot.liftAlgHom_of W.polynomial (aeval x) y he X).trans (aeval_X x)
  have hy : v (AdjoinRoot.root W.polynomial) = y :=
    AdjoinRoot.liftAlgHom_root W.polynomial (aeval x) y he
  refine ⟨v.toRingHom,v.commutes,hx,hy,?_⟩
  intro hd
  have hu : IsUnit (v.toRingHom d) := isUnit_iff_ne_zero.mpr hd
  let f : A →+* L := IsLocalization.Away.lift d hu
  have hf (t : W.CoordinateRing) : f (algebraMap W.CoordinateRing A t) = v t :=
    IsLocalization.Away.lift_eq d hu t
  refine ⟨f,?_,(hf _).trans hx,(hf _).trans hy⟩
  intro c
  rw [IsScalarTower.algebraMap_apply B W.CoordinateRing A,hf]
  exact v.commutes c

end Q484.Crystal

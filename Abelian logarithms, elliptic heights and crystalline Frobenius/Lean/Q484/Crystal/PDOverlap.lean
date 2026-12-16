import Q484.Crystal.PDInfinityRing
import Q484.Crystal.PDLocEquation

namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra V.CoordinateRing A] [IsScalarTower R V.CoordinateRing A]
    [Algebra (pdInfinityRing V) B] [IsScalarTower R (pdInfinityRing V) B]
    [IsLocalization.Away (AdjoinRoot.root V.polynomial) A]
    [IsLocalization.Away (AdjoinRoot.root (pdInfinityPolynomial V)) B]

theorem pdOverlapToInfinity :
    ∃ f : A →ₐ[R] B, f (pdLocX V A) = pdInfX V B * f (pdLocY V A) ∧
      pdInfZ V B * f (pdLocY V A) = 1 := by
  let x := pdInfX V B
  let z := pdInfZ V B
  let t : B := IsLocalization.Away.invSelf (AdjoinRoot.root (pdInfinityPolynomial V))
  have ht : z*t = 1 := IsLocalization.Away.mul_invSelf _
  have hu : IsUnit t := ⟨⟨t,z,(mul_comm _ _).trans ht,ht⟩,rfl⟩
  have he : V.polynomial.eval₂ (aeval (x*t) : R[X] →ₐ[R] B).toRingHom t = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
      eval₂_pow,eval₂_X,eval₂_C]
    change t^2 + aeval (x*t) (C V.a₁ * X + C V.a₃) * t -
      aeval (x*t) (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆) = 0
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
    have h : pdInfinityEq V x z = 0 := pdInfEquation V B
    unfold pdInfinityEq at h
    linear_combination t^3*h -
      (t^2 + algebraMap R B V.a₁*x*t^2 + algebraMap R B V.a₃*t*(1+z*t) -
       algebraMap R B V.a₂*x^2*t^2 - algebraMap R B V.a₄*x*t*(1+z*t) -
       algebraMap R B V.a₆*(1+z*t+(z*t)^2))*ht
  let g := AdjoinRoot.liftAlgHom V.polynomial (aeval (x*t)) t he
  have gx : g (AdjoinRoot.of V.polynomial X) = x*t :=
    (AdjoinRoot.liftAlgHom_of V.polynomial (aeval (x*t)) t he X).trans (aeval_X _)
  have gy : g (AdjoinRoot.root V.polynomial) = t :=
    AdjoinRoot.liftAlgHom_root V.polynomial (aeval (x*t)) t he
  have hg : IsUnit (g (AdjoinRoot.root V.polynomial)) := gy.symm ▸ hu
  let f : A →ₐ[R] B := IsLocalization.Away.liftAlgHom _ hg
  have hf (r : V.CoordinateRing) : f (algebraMap V.CoordinateRing A r) = g r := by
    simp [f]
  refine ⟨f,?_,?_⟩
  · rw [pdLocX,pdLocY,hf,hf,gx,gy]
  · rw [pdLocY,hf,gy]
    exact ht

theorem pdOverlapToAffine :
    ∃ f : B →ₐ[R] A, f (pdInfX V B) = pdLocX V A * f (pdInfZ V B) ∧
      pdLocY V A * f (pdInfZ V B) = 1 := by
  let x := pdLocX V A
  let y := pdLocY V A
  let t : A := IsLocalization.Away.invSelf (AdjoinRoot.root V.polynomial)
  have ht : y*t = 1 := IsLocalization.Away.mul_invSelf _
  have hu : IsUnit t := ⟨⟨t,y,(mul_comm _ _).trans ht,ht⟩,rfl⟩
  have he : (pdInfinityPolynomial V).eval₂ (aeval (x*t) : R[X] →ₐ[R] A).toRingHom t = 0 := by
    rw [pdInfinity_eval,pdInfinityEq]
    have h : y^2 + algebraMap R A V.a₁*x*y + algebraMap R A V.a₃*y -
      (x^3 + algebraMap R A V.a₂*x^2 + algebraMap R A V.a₄*x + algebraMap R A V.a₆) = 0 :=
      ((V.map (algebraMap R A)).equation_iff' _ _).mp (pdLocEquation V A)
    linear_combination t^3*h -
      (t*(1+y*t) + algebraMap R A V.a₁*x*t^2 + algebraMap R A V.a₃*t^2)*ht
  let g := AdjoinRoot.liftAlgHom (pdInfinityPolynomial V) (aeval (x*t)) t he
  have gx : g (AdjoinRoot.of (pdInfinityPolynomial V) X) = x*t :=
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial V) (aeval (x*t)) t he X).trans (aeval_X _)
  have gz : g (AdjoinRoot.root (pdInfinityPolynomial V)) = t :=
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial V) (aeval (x*t)) t he
  have hg : IsUnit (g (AdjoinRoot.root (pdInfinityPolynomial V))) := gz.symm ▸ hu
  let f : B →ₐ[R] A := IsLocalization.Away.liftAlgHom _ hg
  have hf (r : pdInfinityRing V) : f (algebraMap (pdInfinityRing V) B r) = g r := by
    simp [f]
  refine ⟨f,?_,?_⟩
  · rw [pdInfX,pdInfZ,hf,hf,gx,gz]
  · rw [pdInfZ,hf,gz]
    exact ht

end Q484.Crystal

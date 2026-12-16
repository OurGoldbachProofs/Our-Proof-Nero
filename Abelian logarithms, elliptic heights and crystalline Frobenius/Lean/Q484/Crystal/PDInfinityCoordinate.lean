import Q484.Crystal.PDInfinityDeriv
import Q484.Crystal.PDFromDerivation

namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)

set_option maxHeartbeats 500000 in
theorem pdInfOrigin :
    ∃ f : pdInfinityRing V →ₐ[R] R,
      f (AdjoinRoot.of (pdInfinityPolynomial V) X) = 0 ∧
      f (AdjoinRoot.root (pdInfinityPolynomial V)) = 0 ∧
      f (pdInfPartial V) = 1 := by
  have he := (pdInfinity_eval V (0 : R) 0).trans (pdInfinity_origin V).1
  let f := AdjoinRoot.liftAlgHom (pdInfinityPolynomial V) (aeval (0 : R)) 0 he
  have hx : f (AdjoinRoot.of (pdInfinityPolynomial V) X) = 0 :=
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial V) (aeval (0 : R)) (0 : R) he X).trans (aeval_X _)
  have hz : f (AdjoinRoot.root (pdInfinityPolynomial V)) = 0 :=
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial V) (aeval (0 : R)) (0 : R) he
  refine ⟨f,hx,hz,?_⟩
  change f (pdInfinityFz V (AdjoinRoot.of (pdInfinityPolynomial V) X)
    (AdjoinRoot.root (pdInfinityPolynomial V))) = 1
  simp [pdInfinityFz,hx,hz]

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra (pdInfinityRing V) A]
    [IsScalarTower R (pdInfinityRing V) A] [IsLocalization.Away (pdInfPartial V) A]

theorem pdInfCoordinate (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A)^a = 0) :
    ∃ P : PDCoordinate R A, P.deriv (pdInfX V A) = 1 := by
  obtain ⟨d,hx⟩ := pdInfDeriv_x V A
  refine ⟨pdCoordinateOfDerivation d _ hx (pdInfAwayGen V A) p hp a ha,?_⟩
  rw [pdCoordinateOfDerivation_apply,hx]

end Q484.Crystal


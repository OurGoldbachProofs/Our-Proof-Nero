import Q484.Crystal.PDLocGen

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

theorem pdLocEquation :
    (V.map (algebraMap R A)).Equation (pdLocX V A) (pdLocY V A) := by
  let i := IsScalarTower.toAlgHom R V.CoordinateRing A
  have eq : i.comp (AdjoinRoot.ofAlgHom R V.polynomial) = aeval (pdLocX V A) :=
    Polynomial.algHom_ext (aeval_X _).symm
  have he := congrArg (algebraMap V.CoordinateRing A) (AdjoinRoot.eval₂_root V.polynomial)
  rw [hom_eval₂,map_zero] at he
  change V.polynomial.eval₂ (i.comp (AdjoinRoot.ofAlgHom R V.polynomial)).toRingHom
    (pdLocY V A) = 0 at he
  rw [eq] at he
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
    eval₂_pow,eval₂_X,eval₂_C] at he
  let u := pdLocX V A
  let v := pdLocY V A
  change v^2 + aeval u (C V.a₁ * X + C V.a₃) * v -
    aeval u (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆) = 0 at he
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,add_mul,← add_assoc] at he
  rw [equation_iff']
  exact he

end Q484.Crystal

import Q484.Crystal.PDGen

namespace Q484.Crystal
noncomputable section
open Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)

def pdInfinityPolynomial : R[X][X] :=
  X + C (C V.a₁ * X) * X + C (C V.a₃) * X^2 - C (X^3) -
  C (C V.a₂ * X^2) * X - C (C V.a₄ * X) * X^2 - C (C V.a₆) * X^3

abbrev pdInfinityRing := AdjoinRoot (pdInfinityPolynomial V)

variable {A : Type*} [CommRing A] [Algebra R A]

def pdInfinityEq (x z : A) : A :=
  z + algebraMap R A V.a₁*x*z + algebraMap R A V.a₃*z^2 - x^3 -
  algebraMap R A V.a₂*x^2*z - algebraMap R A V.a₄*x*z^2 - algebraMap R A V.a₆*z^3

def pdInfinityFx (x z : A) : A :=
  algebraMap R A V.a₁*z - 3*x^2 - 2*algebraMap R A V.a₂*x*z - algebraMap R A V.a₄*z^2

def pdInfinityFz (x z : A) : A :=
  1 + algebraMap R A V.a₁*x + 2*algebraMap R A V.a₃*z - algebraMap R A V.a₂*x^2 -
  2*algebraMap R A V.a₄*x*z - 3*algebraMap R A V.a₆*z^2

theorem pdInfinity_origin : pdInfinityEq V (0 : A) 0 = 0 ∧ pdInfinityFz V (0 : A) 0 = 1 := by
  simp [pdInfinityEq,pdInfinityFz]

theorem pdInfinity_eval (x z : A) :
    (pdInfinityPolynomial V).eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom z =
      pdInfinityEq V x z := by
  simp only [pdInfinityPolynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  change z + aeval x (C V.a₁ * X) * z + aeval x (C V.a₃) * z^2 - aeval x (X^3) -
    aeval x (C V.a₂ * X^2) * z - aeval x (C V.a₄ * X) * z^2 - aeval x (C V.a₆) * z^3 = _
  simp only [map_mul,map_pow,aeval_X,aeval_C,pdInfinityEq]

theorem pdInfinity_diff (x z : A) (h : pdInfinityEq V x z = 0) :
    pdInfinityFx V x z • D R A x + pdInfinityFz V x z • D R A z = 0 := by
  have e := congrArg (D R A) h
  simp only [pdInfinityEq,map_sub,map_add,Derivation.leibniz,Derivation.map_algebraMap,
    map_zero,pow_succ,pow_zero,one_mul] at e
  unfold pdInfinityFx pdInfinityFz
  convert e using 1
  module

theorem pdInfinity_gen (x z : A) (h : pdInfinityEq V x z = 0)
    (gen : ∀ y : A, ∃ t ∈ Algebra.adjoin R ({x,z} : Set A),
      IsUnit t ∧ y*t ∈ Algebra.adjoin R ({x,z} : Set A))
    (hz : IsUnit (pdInfinityFz V x z)) :
    ∀ w : KaehlerDifferential R A, ∃ c : A, c • D R A x = w :=
  pdGen_of_relation x z gen hz (pdInfinity_diff V x z h)

end
end Q484.Crystal

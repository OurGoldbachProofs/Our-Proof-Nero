import Q484.Crystal.PDNormalized
import Q484.Crystal.TwoChartComparison

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

structure PDCoordinate (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] where
  coeff : Ω[A⁄R] ≃ₗ[A] A
  nilpotent : ∀ a : A, ∃ n : ℕ,
    (((coeff.restrictScalars R).toLinearMap.comp (D R A).toLinearMap) ^ n) a = 0

namespace PDCoordinate
variable (P : PDCoordinate R A)

abbrev deriv : Module.End R A :=
  (P.coeff.restrictScalars R).toLinearMap.comp (D R A).toLinearMap

def forms : pdNormalized P.deriv ≃ₗ[R] Ω[A⁄R] :=
  (pdNormalizedEquiv P.deriv P.nilpotent).trans (P.coeff.restrictScalars R).symm

def boundary : A →ₗ[R] pdNormalized P.deriv :=
  P.forms.symm.toLinearMap.comp (D R A).toLinearMap

theorem boundary_coeff (a : A) (n : ℕ) :
    (P.boundary a).val (n+1) = (P.deriv ^ (n+1)) a := by
  change ((pdNormalizedEquiv P.deriv P.nilpotent).symm (P.deriv a)).val (n+1) = _
  rw [pdNormalizedEquiv_symm_apply,pow_succ,Module.End.mul_apply]

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    (Q : PDCoordinate R T)

def restrict : pdNormalized P.deriv →ₗ[R] pdNormalized Q.deriv :=
  Q.forms.symm.toLinearMap.comp
    (((KaehlerDifferential.map R R A T).restrictScalars R).comp P.forms.toLinearMap)

theorem restrict_boundary (a : A) :
    P.restrict Q (P.boundary a) = Q.boundary (algebraMap A T a) := by
  change Q.forms.symm (KaehlerDifferential.map R R A T
    (P.forms (P.forms.symm (D R A a)))) = Q.forms.symm (D R T (algebraMap A T a))
  rw [LinearEquiv.apply_symm_apply,KaehlerDifferential.map_D]

end PDCoordinate
end
end Q484.Crystal

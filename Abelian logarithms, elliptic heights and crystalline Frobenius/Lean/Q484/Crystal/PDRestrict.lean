import Q484.Crystal.PDCoordinate

namespace Q484.Crystal.PDCoordinate
open KaehlerDifferential
variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    (P : PDCoordinate R A) (Q : PDCoordinate R T)

theorem forms_at_coordinate (x : A) (hx : P.deriv x = 1) (z : pdNormalized P.deriv) :
    P.forms z = z.val 1 • D R A x := by
  apply P.coeff.injective
  change P.coeff (P.coeff.symm (z.val 1)) = P.coeff (z.val 1 • D R A x)
  change P.coeff (D R A x) = 1 at hx
  rw [LinearEquiv.apply_symm_apply,map_smul,hx,smul_eq_mul,mul_one]

theorem restrict_initial (x : A) (hx : P.deriv x = 1) (z : pdNormalized P.deriv) :
    (P.restrict Q z).val 1 = algebraMap A T (z.val 1) * Q.deriv (algebraMap A T x) := by
  have h : Q.forms (P.restrict Q z) = KaehlerDifferential.map R R A T (P.forms z) :=
    Q.forms.apply_symm_apply _
  apply_fun Q.coeff at h
  rw [P.forms_at_coordinate x hx,map_smul,KaehlerDifferential.map_D,
    ← algebraMap_smul T,map_smul,smul_eq_mul] at h
  change Q.coeff (Q.coeff.symm ((P.restrict Q z).val 1)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem restrict_unique (x : A) (hx : P.deriv x = 1)
    (g : pdNormalized P.deriv →ₗ[R] pdNormalized Q.deriv)
    (hg : ∀ z, (g z).val 1 = algebraMap A T (z.val 1) * Q.deriv (algebraMap A T x)) :
    g = P.restrict Q := by
  apply LinearMap.ext
  intro z
  apply pdInitial_injective Q.deriv
  exact (hg z).trans (P.restrict_initial Q x hx z).symm

end Q484.Crystal.PDCoordinate

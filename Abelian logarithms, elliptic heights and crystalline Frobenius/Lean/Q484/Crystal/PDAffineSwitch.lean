import Q484.Crystal.PDAffineCoordinate
import Q484.Crystal.PDRestrict

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential

namespace PDCoordinate
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P Q : PDCoordinate R A)

def switch : pdNormalized P.deriv ≃ₗ[R] pdNormalized Q.deriv :=
  P.forms.trans Q.forms.symm

theorem switch_boundary (f : A) : P.switch Q (P.boundary f) = Q.boundary f := by
  change Q.forms.symm (P.forms (P.forms.symm (D R A f))) = _
  rw [LinearEquiv.apply_symm_apply] <;> rfl

theorem switch_trans (S : PDCoordinate R A) (t : pdNormalized P.deriv) :
    Q.switch S (P.switch Q t) = P.switch S t := by
  change S.forms.symm (Q.forms (Q.forms.symm (P.forms t))) = _
  rw [LinearEquiv.apply_symm_apply] <;> rfl

theorem switch_coeff (x : A) (hx : P.deriv x = 1) (t : pdNormalized P.deriv) (n : ℕ) :
    (P.switch Q t).val (n+1) = (Q.deriv ^ n) (t.val 1 * Q.deriv x) := by
  change (Q.forms.symm (P.forms t)).val (n+1) = _
  rw [P.forms_at_coordinate x hx]
  change ((pdNormalizedEquiv Q.deriv Q.nilpotent).symm
    (Q.coeff (t.val 1 • D R A x))).val (n+1) = _
  rw [pdNormalizedEquiv_symm_apply,map_smul,smul_eq_mul] <;> rfl

theorem switch_restrict {T : Type*} [CommRing T] [Algebra R T] [Algebra A T]
    [IsScalarTower R A T] (S U : PDCoordinate R T) (t : pdNormalized P.deriv) :
    S.switch U (P.restrict S t) = Q.restrict U (P.switch Q t) := by
  change U.forms.symm (S.forms (S.forms.symm
    (KaehlerDifferential.map R R A T (P.forms t)))) =
    U.forms.symm (KaehlerDifferential.map R R A T (Q.forms (Q.forms.symm (P.forms t))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end PDCoordinate

variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

theorem pdAffineOverlap (M : Submonoid V.CoordinateRing) [IsLocalization M A]
    (hx : IsUnit (algebraMap V.CoordinateRing A (pdFx V)))
    (hy : IsUnit (algebraMap V.CoordinateRing A (pdFy V)))
    (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A)^a = 0) :
    ∃ P Q : PDCoordinate R A, P.deriv (pdLocX V A) = 1 ∧ Q.deriv (pdLocY V A) = 1 ∧
      (∀ t : pdNormalized P.deriv, ∀ n : ℕ, (P.switch Q t).val (n+1) =
        (Q.deriv ^ n) (t.val 1 * (-(↑hx.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFy V)))) ∧
      (∀ t : pdNormalized Q.deriv, ∀ n : ℕ, (Q.switch P t).val (n+1) =
        (P.deriv ^ n) (t.val 1 * (-(↑hy.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFx V)))) := by
  obtain ⟨d,dx,dy⟩ := pdLocDeriv V A M 1
    (-(↑hy.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFx V)) (by
      rw [← mul_assoc,mul_neg,hy.mul_val_inv]; ring)
  obtain ⟨e,ex,ey⟩ := pdLocDeriv V A M
    (-(↑hx.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFy V)) 1 (by
      rw [← mul_assoc,mul_neg,hx.mul_val_inv]; ring)
  have gx := pdLocGen_x V A M (pdLocEquation V A) (by
    simpa only [pdFy,map_add,map_mul,map_ofNat,← IsScalarTower.algebraMap_apply] using hy)
  have gy := pdLocGen_y V A M (pdLocEquation V A) (by
    simpa only [pdFx,map_sub,map_add,map_mul,map_pow,map_ofNat,
      ← IsScalarTower.algebraMap_apply] using hx)
  let P := pdCoordinateOfDerivation d _ dx gx p hp a ha
  let Q := pdCoordinateOfDerivation e _ ey gy p hp a ha
  have hP (z : A) : P.deriv z = d z := pdCoordinateOfDerivation_apply d _ dx gx p hp a ha z
  have hQ (z : A) : Q.deriv z = e z := pdCoordinateOfDerivation_apply e _ ey gy p hp a ha z
  refine ⟨P,Q,(hP _).trans dx,(hQ _).trans ey,?_,?_⟩
  · intro t n
    rw [P.switch_coeff Q _ ((hP _).trans dx),hQ,ex]
  · intro t n
    rw [Q.switch_coeff P _ ((hQ _).trans ey),hP,dy]

end
end Q484.Crystal

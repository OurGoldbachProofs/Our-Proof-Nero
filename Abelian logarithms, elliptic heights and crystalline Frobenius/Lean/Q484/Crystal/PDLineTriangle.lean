import Q484.Crystal.PDLineCoordinate
import Q484.Crystal.KahlerLinePD

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R]

theorem pdLine_iterate (f : R[X]) (n : ℕ) :
    (pdLineDeriv R ^ n) f = lineExpansion (X : R[X]) f n := by
  induction n generalizing f with
  | zero => rw [lineExpansion_zero]; simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,pdLineDeriv_apply,ih,lineExpansion_succ]

theorem pdLine_triangle (w : Ω[R[X]⁄R]) :
    ((pdLineCoordinate R).forms.symm w).val =
      pdPrimitive (lineExpansion (X : R[X]) (polynomialEquiv R w)) := by
  apply Finsupp.ext
  intro n
  cases n with
  | zero => exact ((pdLineCoordinate R).forms.symm w).property.1
  | succ n =>
    rw [pdPrimitive_succ,← pdLine_iterate]
    exact pdNormalizedEquiv_symm_apply (pdLineCoordinate R).deriv
      (pdLineCoordinate R).nilpotent (polynomialEquiv R w) n

theorem pdLine_boundary (f : R[X]) :
    ((pdLineCoordinate R).boundary f).val =
      lineExpansion (X : R[X]) f - Finsupp.single 0 f := by
  apply Finsupp.ext
  intro n
  cases n with
  | zero =>
    rw [((pdLineCoordinate R).boundary f).property.1,Finsupp.sub_apply,lineExpansion_zero]
    simp
  | succ n =>
    rw [PDCoordinate.boundary_coeff,Finsupp.sub_apply,Finsupp.single_eq_of_ne
      (Nat.succ_ne_zero n),sub_zero]
    exact pdLine_iterate f _

end Q484.Crystal


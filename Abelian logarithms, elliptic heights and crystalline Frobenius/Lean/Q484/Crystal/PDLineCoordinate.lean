import Q484.Crystal.PDCoordinate
import Q484.Crystal.PDExact

namespace Q484.Crystal
noncomputable section
open Polynomial KaehlerDifferential
variable (R : Type*) [CommRing R]

def pdLineDeriv : Module.End R R[X] :=
  ((polynomialEquiv R).restrictScalars R).toLinearMap.comp (D R R[X]).toLinearMap

theorem pdLineDeriv_apply (f : R[X]) : pdLineDeriv R f = derivative f :=
  by change polynomialEquiv R (D R R[X] f) = _; rw [polynomialEquiv_D]

theorem pdLineDeriv_nilpotent (f : R[X]) : ∃ n : ℕ, (pdLineDeriv R ^ n) f = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    refine ⟨m+n,?_⟩
    rw [map_add]
    suffices h : (pdLineDeriv R ^ (m+n)) f = 0 by
      rw [h,zero_add,pow_add,mul_apply_eq_comp,hn,map_zero]
    · rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hm,map_zero]

  | monomial n a =>
    induction n generalizing a with
    | zero =>
      refine ⟨1,?_⟩
      simp [pdLineDeriv_apply,derivative_monomial]
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih (a * ↑(n+1))
      refine ⟨m+1,?_⟩
      rw [pow_succ,mul_apply_eq_comp,pdLineDeriv_apply,derivative_monomial]
      simpa [mul_comm] using hm

def pdLineCoordinate : PDCoordinate R R[X] where
  coeff := polynomialEquiv R
  nilpotent := pdLineDeriv_nilpotent R

end
end Q484.Crystal



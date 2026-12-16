import Q484.Crystal.TracePolynomialOrder

namespace Q484.Crystal
open Polynomial

theorem trace_transcendental {L U : Type*} [Field L] [CommRing U] [Algebra L U]
    (f : U →ₐ[L] LaurentSeries L) (u : U) (ou : (f u).order = -2) :
    Transcendental L u := by
  rintro ⟨A, ha, hz⟩
  have ord := trace_polynomial_order f u ou A ha
  rw [hz, map_zero, HahnSeries.order_zero] at ord
  have hd : A.natDegree = 0 := by omega
  have eq := congrArg (fun P : L[X] => f (aeval u P)) (eq_C_of_natDegree_eq_zero hd)
  simp only [hz, map_zero, aeval_C, f.commutes] at eq
  have hc : A.coeff 0 = 0 :=
    (algebraMap L (LaurentSeries L)).injective (eq.symm.trans (map_zero _).symm)
  exact ha ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, map_zero]))

end Q484.Crystal
